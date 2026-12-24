(* Layer L2 of qed8s (docs/SPEC.md sections 4, 6 and 8.3): separation on one node, with pods,
   channels and DMA devices created and removed at runtime.

   An abstract model of the node state of SPEC section 4, for any number of frames, devices and
   pods (all identifiers are natural numbers, without bound):
   - owner, shared: who holds each memory frame, privately or as a channel between two domains;
     what a domain can reach with the CPU (acc) is exactly these frames;
   - devof, dma: which domain each DMA device is assigned to, and which frames the SMMU lets it
     reach;
   - mem, devst, regs: frame contents, internal device state, virtual CPU state.

   Ctl stands for the proven components (VM manager, node agent, crypto component). It performs
   the operations of the VM manager interface: giving and taking frames, channels and devices,
   SMMU mappings and initial registers. Every other domain (pods, the node VM) runs arbitrary code:
   each of its steps writes values that are an arbitrary function (F, G) of everything it can
   observe. Its devices do DMA on its behalf, within the SMMU mappings.

   Results, for every sequence of steps:
   - P2 and P4 hold as invariants, and P3: a frame that is free holds zeros;
   - P1 integrity: a step of a domain changes only what it can reach;
   - P1 confidentiality (D8): what domain u observes is the same as in the run with every step
     removed that the policy does not allow to flow to u. The policy is transitive: domains of
     the same group (owner) may affect each other, Ctl may affect everyone, nobody affects Ctl.

   Hypotheses, from the layer below (L1 and L0): the kernel implements these operations (seL4
   functional correctness, extended to the SMMU), and the SMMU confines a device to its mappings
   (X1). Timing is excluded. Device interrupts are not modelled here (see the interrupt model in
   qedsweeper). *)

theory Node
  imports Main
begin

text \<open>\<open>NodeVM o\<close> is the node VM that serves owner \<open>o\<close> (SPEC D22): one per owner with pods
  that use a device without SR-IOV. \<open>grp\<close> gives it its owner's group; a node VM shared by
  several owners would not fit the policy, and the dynamic-VM model of qedsweeper shows the
  channel it opens.\<close>
datatype dom = Pod nat | NodeVM nat | Ctl

type_synonym frame = nat
type_synonym dev = nat
type_synonym val = nat

record st =
  owner  :: "frame \<Rightarrow> dom option"
  shared :: "frame \<Rightarrow> (dom \<times> dom) option"
  mem    :: "frame \<Rightarrow> val"
  devof  :: "dev \<Rightarrow> dom option"
  dma    :: "dev \<Rightarrow> frame set"
  devst  :: "dev \<Rightarrow> val"
  regs   :: "dom \<Rightarrow> val"

text \<open>Frames domain d can reach with the CPU: owned by d, or a channel with d at one end.\<close>

definition acc :: "st \<Rightarrow> dom \<Rightarrow> frame set" where
  "acc s d = {f. owner s f = Some d \<or> (\<exists>e. shared s f = Some (d, e) \<or> shared s f = Some (e, d))}"

lemma acc_upd [simp]:
  "acc (s\<lparr>mem := m\<rparr>) = acc s" "acc (s\<lparr>regs := r\<rparr>) = acc s" "acc (s\<lparr>devst := y\<rparr>) = acc s"
  "acc (s\<lparr>devof := z\<rparr>) = acc s" "acc (s\<lparr>dma := w\<rparr>) = acc s"
  by (simp_all add: acc_def fun_eq_iff)

definition free :: "st \<Rightarrow> frame \<Rightarrow> bool" where
  "free s f \<longleftrightarrow> owner s f = None \<and> shared s f = None"

text \<open>What a domain observes (its projection): the contents and holders of the frames it can
  reach, its virtual CPU, and the state and mappings of its devices.\<close>

type_synonym view =
  "(frame \<Rightarrow> (val \<times> dom option \<times> (dom \<times> dom) option) option) \<times> val \<times> (dev \<Rightarrow> (val \<times> frame set) option)"

definition view :: "st \<Rightarrow> dom \<Rightarrow> view" where
  "view s d =
     ((\<lambda>f. if f \<in> acc s d then Some (mem s f, owner s f, shared s f) else None),
      regs s d,
      (\<lambda>x. if devof s x = Some d then Some (devst s x, dma s x) else None))"

text \<open>What Ctl observes: only the control state, never the contents of memory.\<close>

definition ctl :: "st \<Rightarrow> (frame \<Rightarrow> dom option) \<times> (frame \<Rightarrow> (dom \<times> dom) option) \<times> (dev \<Rightarrow> dom option) \<times> (dev \<Rightarrow> frame set)" where
  "ctl s = (owner s, shared s, devof s, dma s)"

datatype act =
    Write dom frame nat        \<comment> \<open>a domain writes a frame\<close>
  | Run dom nat                \<comment> \<open>a domain changes its virtual CPU state\<close>
  | Dma dom dev frame nat      \<comment> \<open>a device of the domain reads and writes by DMA\<close>
  | Give frame dom             \<comment> \<open>VM manager: a free frame to a domain\<close>
  | Take frame                 \<comment> \<open>VM manager: a frame back, wiped (P3), unmapped from all devices\<close>
  | Share frame dom dom        \<comment> \<open>VM manager: a free frame as a channel\<close>
  | Unshare frame              \<comment> \<open>VM manager: a channel back, wiped, unmapped\<close>
  | Assign dev dom             \<comment> \<open>VM manager: a free device to a domain, reset (P4c)\<close>
  | Release dev                \<comment> \<open>VM manager: a device back, all mappings removed\<close>
  | MapDma dev frame           \<comment> \<open>VM manager: SMMU mapping, only to a frame of the device's domain\<close>
  | UnmapDma dev frame
  | SetRegs dom val            \<comment> \<open>VM manager: initial virtual CPU state from the pod's spec\<close>

fun actor :: "act \<Rightarrow> dom" where
  "actor (Write d _ _) = d"
| "actor (Run d _) = d"
| "actor (Dma d _ _ _) = d"
| "actor _ = Ctl"

locale node =
  fixes kern :: "frame set"              \<comment> \<open>kernel memory and page tables\<close>
    and grp  :: "dom \<Rightarrow> nat"             \<comment> \<open>the group (owner) of each domain\<close>
    and F    :: "nat \<Rightarrow> view \<Rightarrow> val"     \<comment> \<open>arbitrary code of the domains\<close>
    and G    :: "nat \<Rightarrow> view \<Rightarrow> val"
begin

definition pol :: "dom \<Rightarrow> dom \<Rightarrow> bool" where
  "pol d e \<longleftrightarrow> d = e \<or> d = Ctl \<or> (d \<noteq> Ctl \<and> e \<noteq> Ctl \<and> grp d = grp e)"

lemma pol_refl [simp]: "pol d d" and pol_ctl [simp]: "pol Ctl d"
  by (auto simp: pol_def)

lemma pol_trans: "pol a b \<Longrightarrow> pol b c \<Longrightarrow> pol a c"
  by (auto simp: pol_def)

fun step :: "act \<Rightarrow> st \<Rightarrow> st" where
  "step (Write d f k) s =
     (if f \<in> acc s d then s\<lparr>mem := (mem s)(f := F k (view s d))\<rparr> else s)"
| "step (Run d k) s =
     (if d \<noteq> Ctl then s\<lparr>regs := (regs s)(d := F k (view s d))\<rparr> else s)"
| "step (Dma d x f k) s =
     (if devof s x = Some d \<and> f \<in> dma s x
      then s\<lparr>mem := (mem s)(f := F k (view s d)), devst := (devst s)(x := G k (view s d))\<rparr> else s)"
| "step (Give f d) s =
     (if f \<notin> kern \<and> free s f \<and> d \<noteq> Ctl then s\<lparr>owner := (owner s)(f := Some d)\<rparr> else s)"
| "step (Take f) s =
     (if owner s f \<noteq> None
      then s\<lparr>owner := (owner s)(f := None), mem := (mem s)(f := 0), dma := (\<lambda>x. dma s x - {f})\<rparr> else s)"
| "step (Share f d e) s =
     (if f \<notin> kern \<and> free s f \<and> d \<noteq> e \<and> d \<noteq> Ctl \<and> e \<noteq> Ctl \<and> pol d e \<and> pol e d
      then s\<lparr>shared := (shared s)(f := Some (d, e))\<rparr> else s)"
| "step (Unshare f) s =
     (if shared s f \<noteq> None
      then s\<lparr>shared := (shared s)(f := None), mem := (mem s)(f := 0), dma := (\<lambda>x. dma s x - {f})\<rparr> else s)"
| "step (Assign x d) s =
     (if devof s x = None \<and> d \<noteq> Ctl
      then s\<lparr>devof := (devof s)(x := Some d), devst := (devst s)(x := 0)\<rparr> else s)"
| "step (Release x) s = s\<lparr>devof := (devof s)(x := None), dma := (dma s)(x := {})\<rparr>"
| "step (MapDma x f) s =
     (if \<exists>d. devof s x = Some d \<and> f \<in> acc s d then s\<lparr>dma := (dma s)(x := insert f (dma s x))\<rparr> else s)"
| "step (UnmapDma x f) s = s\<lparr>dma := (dma s)(x := dma s x - {f})\<rparr>"
| "step (SetRegs d v) s = s\<lparr>regs := (regs s)(d := v)\<rparr>"

definition s0 :: st where
  "s0 = \<lparr>owner = \<lambda>_. None, shared = \<lambda>_. None, mem = \<lambda>_. 0, devof = \<lambda>_. None,
         dma = \<lambda>_. {}, devst = \<lambda>_. 0, regs = \<lambda>_. 0\<rparr>"

definition run :: "act list \<Rightarrow> st \<Rightarrow> st" where
  "run as s = foldl (\<lambda>s a. step a s) s as"

lemma run_simps [simp]: "run [] s = s" "run (a # as) s = run as (step a s)"
  by (simp_all add: run_def)

section \<open>Invariants: P2, P3, P4\<close>

definition inv :: "st \<Rightarrow> bool" where
  "inv s \<longleftrightarrow>
     (\<forall>f. owner s f \<noteq> None \<longrightarrow> shared s f = None)                                    \<comment> \<open>P2c\<close>
   \<and> (\<forall>f d e. shared s f = Some (d, e) \<longrightarrow> d \<noteq> e \<and> d \<noteq> Ctl \<and> e \<noteq> Ctl \<and> pol d e \<and> pol e d) \<comment> \<open>P2b\<close>
   \<and> (\<forall>f. owner s f \<noteq> Some Ctl)
   \<and> (\<forall>f \<in> kern. free s f)                                                           \<comment> \<open>kernel memory never mapped\<close>
   \<and> (\<forall>f. f \<notin> kern \<and> free s f \<longrightarrow> mem s f = 0)                                       \<comment> \<open>P3\<close>
   \<and> (\<forall>x. devof s x \<noteq> Some Ctl)
   \<and> (\<forall>x d. devof s x = Some d \<longrightarrow> dma s x \<subseteq> acc s d)                                \<comment> \<open>P4a\<close>
   \<and> (\<forall>x. devof s x = None \<longrightarrow> dma s x = {})"                                       \<comment> \<open>P4b\<close>

lemma inv_s0: "inv s0"
  by (simp add: inv_def s0_def free_def)

lemma acc_ctl_empty:
  assumes "inv s" shows "acc s Ctl = {}"
proof -
  have "\<forall>f. owner s f \<noteq> Some Ctl" "\<forall>f d e. shared s f = Some (d, e) \<longrightarrow> d \<noteq> Ctl \<and> e \<noteq> Ctl"
    using assms by (auto simp: inv_def)
  then show ?thesis by (auto simp: acc_def)
qed

lemma acc_not_free: "f \<in> acc s d \<Longrightarrow> \<not> free s f"
  by (auto simp: acc_def free_def)

lemma acc_not_kern: "inv s \<Longrightarrow> f \<in> acc s d \<Longrightarrow> f \<notin> kern"
  using acc_not_free by (auto simp: inv_def)

text \<open>Two domains reach a common frame only if the policy allows flows both ways (P2a-c).\<close>

lemma common_frame:
  assumes "inv s" "f \<in> acc s d" "f \<in> acc s u" "d \<noteq> u"
  shows "pol d u"
proof (cases "owner s f")
  case None
  with assms obtain a b where ab: "shared s f = Some (a, b)" "d \<in> {a, b}" "u \<in> {a, b}"
    by (auto simp: acc_def)
  with assms(1) show ?thesis using assms(4) by (auto simp: inv_def)
next
  case (Some o)
  with assms(1) have "shared s f = None" by (auto simp: inv_def)
  with assms Some show ?thesis by (auto simp: acc_def)
qed

lemma inv_step: "inv s \<Longrightarrow> inv (step a s)"
proof (cases a)
  case (Write d f k)
  assume i: "inv s"
  show ?thesis using i acc_not_free[of f s d] unfolding Write
    by (auto simp: inv_def acc_def free_def)
next
  case (Run d k)
  assume "inv s" then show ?thesis unfolding Run by (auto simp: inv_def acc_def free_def)
next
  case (Dma d x f k)
  assume i: "inv s"
  show ?thesis
  proof (cases "devof s x = Some d \<and> f \<in> dma s x")
    case True
    with i have "f \<in> acc s d" unfolding inv_def by blast
    with i True acc_not_free[of f s d] show ?thesis unfolding Dma
      by (auto simp: inv_def acc_def free_def)
  qed (use i Dma in auto)
next
  case (Give f d)
  assume i: "inv s"
  show ?thesis
  proof (cases "f \<notin> kern \<and> free s f \<and> d \<noteq> Ctl")
    case True
    have "acc s e \<subseteq> acc (s\<lparr>owner := (owner s)(f := Some d)\<rparr>) e" for e
      using True by (auto simp: acc_def free_def)
    with i True show ?thesis unfolding Give
      by (auto simp: inv_def free_def; fastforce)
  qed (use i Give in auto)
next
  case (Take f)
  assume i: "inv s"
  show ?thesis
  proof (cases "owner s f \<noteq> None")
    case True
    let ?t = "s\<lparr>owner := (owner s)(f := None), mem := (mem s)(f := 0), dma := (\<lambda>x. dma s x - {f})\<rparr>"
    have "acc s e - {f} \<subseteq> acc ?t e" for e by (auto simp: acc_def)
    with i True show ?thesis unfolding Take
      by (auto simp: inv_def free_def; fastforce)
  qed (use i Take in auto)
next
  case (Share f d e)
  assume i: "inv s"
  show ?thesis
  proof (cases "f \<notin> kern \<and> free s f \<and> d \<noteq> e \<and> d \<noteq> Ctl \<and> e \<noteq> Ctl \<and> pol d e \<and> pol e d")
    case True
    have "acc s c \<subseteq> acc (s\<lparr>shared := (shared s)(f := Some (d, e))\<rparr>) c" for c
      using True by (auto simp: acc_def free_def)
    with i True show ?thesis unfolding Share
      by (auto simp: inv_def free_def; fastforce)
  qed (use i Share in auto)
next
  case (Unshare f)
  assume i: "inv s"
  show ?thesis
  proof (cases "shared s f \<noteq> None")
    case True
    let ?t = "s\<lparr>shared := (shared s)(f := None), mem := (mem s)(f := 0), dma := (\<lambda>x. dma s x - {f})\<rparr>"
    have "acc s e - {f} \<subseteq> acc ?t e" for e by (auto simp: acc_def)
    with i True show ?thesis unfolding Unshare
      by (auto simp: inv_def free_def; fastforce)
  qed (use i Unshare in auto)
next
  case (Assign x d)
  assume "inv s" then show ?thesis unfolding Assign by (auto simp: inv_def free_def)
next
  case (Release x)
  assume "inv s" then show ?thesis unfolding Release by (auto simp: inv_def free_def)
next
  case (MapDma x f)
  assume "inv s" then show ?thesis unfolding MapDma by (auto simp: inv_def free_def)
next
  case (UnmapDma x f)
  assume "inv s" then show ?thesis unfolding UnmapDma by (auto simp: inv_def free_def; blast)
next
  case (SetRegs d v)
  assume "inv s" then show ?thesis unfolding SetRegs by (auto simp: inv_def free_def)
qed

lemma inv_run: "inv s \<Longrightarrow> inv (run as s)"
  by (induction as arbitrary: s) (auto simp: inv_step)

theorem invariants: "inv (run as s0)"
  by (simp add: inv_run inv_s0)

section \<open>P1 integrity: a step of a domain changes only what it can reach\<close>

theorem integrity:
  assumes "inv s" "actor a = d" "d \<noteq> Ctl"
  shows "ctl (step a s) = ctl s"
    and "f \<notin> acc s d \<Longrightarrow> mem (step a s) f = mem s f"
    and "e \<noteq> d \<Longrightarrow> regs (step a s) e = regs s e"
    and "devof s x \<noteq> Some d \<Longrightarrow> devst (step a s) x = devst s x"
  using assms by (cases a; auto simp: ctl_def inv_def; blast)+

section \<open>P1 confidentiality (D8)\<close>

definition same :: "dom \<Rightarrow> st \<Rightarrow> st \<Rightarrow> bool" where
  "same u s t \<longleftrightarrow> (if u = Ctl then ctl s = ctl t else view s u = view t u)"

lemma ctl_eq: "ctl s = ctl t \<longleftrightarrow> owner s = owner t \<and> shared s = shared t \<and> devof s = devof t \<and> dma s = dma t"
  by (auto simp: ctl_def)

lemma acc_ctl: "ctl s = ctl t \<Longrightarrow> acc s = acc t"
  by (auto simp: ctl_eq acc_def fun_eq_iff)

text \<open>With the same control state, two states look the same to u if they agree on u's frames,
  virtual CPU and devices.\<close>

lemma view_ctl:
  assumes "ctl s = ctl t"
  shows "view s u = view t u \<longleftrightarrow>
           (\<forall>f \<in> acc s u. mem s f = mem t f) \<and> regs s u = regs t u
         \<and> (\<forall>x. devof s x = Some u \<longrightarrow> devst s x = devst t x)"
  using assms acc_ctl[OF assms] by (auto simp: view_def ctl_eq fun_eq_iff split: if_splits)

lemma view_acc: "view s d = view t d \<Longrightarrow> acc s d = acc t d"
proof
  assume v: "view s d = view t d"
  show "acc s d \<subseteq> acc t d"
  proof
    fix f assume "f \<in> acc s d"
    with fun_cong[OF arg_cong[where f = fst, OF v], of f] show "f \<in> acc t d"
      by (auto simp: view_def split: if_splits)
  qed
  show "acc t d \<subseteq> acc s d"
  proof
    fix f assume "f \<in> acc t d"
    with fun_cong[OF arg_cong[where f = fst, OF v], of f] show "f \<in> acc s d"
      by (auto simp: view_def split: if_splits)
  qed
qed

lemma ctl_step: "ctl s = ctl t \<Longrightarrow> ctl (step a s) = ctl (step a t)"
  by (cases a) (auto simp: ctl_eq acc_def free_def)

lemma ctl_step_dom: "actor a \<noteq> Ctl \<Longrightarrow> ctl (step a s) = ctl s"
  by (cases a) (auto simp: ctl_def)

text \<open>Weak step consistency: if two states look the same to u, to the domain taking the step and
  to Ctl, they still look the same to u after the step.\<close>

lemma step_consistent:
  assumes i: "inv s" "inv t" and c: "ctl s = ctl t"
      and su: "same u s t" and sa: "same (actor a) s t"
  shows "same u (step a s) (step a t)"
proof (cases "u = Ctl")
  case True then show ?thesis using ctl_step[OF c] by (simp add: same_def)
next
  case uc: False
  have vu: "view s u = view t u" using su uc by (simp add: same_def)
  have A: "acc s = acc t" using acc_ctl[OF c] .
  have E: "owner s = owner t" "shared s = shared t" "devof s = devof t" "dma s = dma t"
    using c by (auto simp: ctl_eq)
  have m: "\<forall>f \<in> acc s u. mem s f = mem t f" "regs s u = regs t u"
          "\<forall>x. devof s x = Some u \<longrightarrow> devst s x = devst t x"
    using vu view_ctl[OF c] by auto
  have c': "ctl (step a s) = ctl (step a t)" using ctl_step[OF c] .
  have goal: "(\<forall>f \<in> acc (step a s) u. mem (step a s) f = mem (step a t) f)
            \<and> regs (step a s) u = regs (step a t) u
            \<and> (\<forall>x. devof (step a s) x = Some u \<longrightarrow> devst (step a s) x = devst (step a t) x)"
  proof (cases a)
    case (Write d f k)
    show ?thesis
    proof (cases "d = Ctl")
      case True then show ?thesis using Write m acc_ctl_empty[OF i(1)] acc_ctl_empty[OF i(2)] by simp
    next
      case False
      then have "view s d = view t d" using sa Write by (simp add: same_def)
      then show ?thesis using Write m A by auto
    qed
  next
    case (Run d k)
    show ?thesis
    proof (cases "d = Ctl")
      case True then show ?thesis using Run m by simp
    next
      case False
      then have "view s d = view t d" using sa Run by (simp add: same_def)
      then show ?thesis using Run m by auto
    qed
  next
    case (Dma d x f k)
    show ?thesis
    proof (cases "devof s x = Some d \<and> f \<in> dma s x")
      case True
      with i(1) have "d \<noteq> Ctl" by (auto simp: inv_def)
      then have "view s d = view t d" using sa Dma by (simp add: same_def)
      then show ?thesis using Dma m E True by auto
    next
      case False then show ?thesis using Dma m E by auto
    qed
  next
    case (Give f d)
    show ?thesis
    proof (cases "f \<notin> kern \<and> free s f \<and> d \<noteq> Ctl")
      case True
      have "free t f" using True E by (simp add: free_def)
      then have "mem s f = 0" "mem t f = 0" using True i by (auto simp: inv_def)
      then show ?thesis using Give m E True by (auto simp: acc_def free_def)
    next
      case False then show ?thesis using Give m E by (auto simp: acc_def free_def)
    qed
  next
    case (Take f)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (Share f d e)
    show ?thesis
    proof (cases "f \<notin> kern \<and> free s f \<and> d \<noteq> e \<and> d \<noteq> Ctl \<and> e \<noteq> Ctl \<and> pol d e \<and> pol e d")
      case True
      have "free t f" using True E by (simp add: free_def)
      then have "mem s f = 0" "mem t f = 0" using True i by (auto simp: inv_def)
      then show ?thesis using Share m E True by (auto simp: acc_def free_def)
    next
      case False then show ?thesis using Share m E by (auto simp: acc_def free_def)
    qed
  next
    case (Unshare f)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (Assign x d)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (Release x)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (MapDma x f)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (UnmapDma x f)
    then show ?thesis using m E by (auto simp: acc_def)
  next
    case (SetRegs d v)
    then show ?thesis using m E by auto
  qed
  then show ?thesis using uc view_ctl[OF c'] by (simp add: same_def)
qed

text \<open>Local respect: a step that the policy does not let flow to u changes nothing u sees.\<close>

lemma local_respect:
  assumes i: "inv s" and np: "\<not> pol (actor a) u"
  shows "same u s (step a s)"
proof -
  have d: "actor a \<noteq> Ctl" "actor a \<noteq> u" using np by auto
  have c: "ctl s = ctl (step a s)" using ctl_step_dom[OF d(1)] by simp
  show ?thesis
  proof (cases "u = Ctl")
    case True then show ?thesis using c by (simp add: same_def)
  next
    case uc: False
    have far: "f \<in> acc s (actor a) \<Longrightarrow> f \<notin> acc s u" for f
      using common_frame[OF i, of f "actor a" u] np d(2) by blast
    have "(\<forall>f \<in> acc s u. mem s f = mem (step a s) f) \<and> regs s u = regs (step a s) u
        \<and> (\<forall>x. devof s x = Some u \<longrightarrow> devst s x = devst (step a s) x)"
    proof (cases a)
      case (Dma d x f k)
      show ?thesis
      proof (cases "devof s x = Some d \<and> f \<in> dma s x")
        case True
        with i have "f \<in> acc s d" unfolding inv_def by blast
        then show ?thesis using far Dma True d by auto
      qed (use Dma in auto)
    qed (use far d in auto)
    then show ?thesis using uc view_ctl[OF c] by (simp add: same_def)
  qed
qed

definition purge :: "dom \<Rightarrow> act list \<Rightarrow> act list" where
  "purge u as = filter (\<lambda>a. pol (actor a) u) as"

lemma same_trans: "same u s s' \<Longrightarrow> same u s t \<Longrightarrow> same u s' t"
  by (auto simp: same_def split: if_splits)

lemma unwinding:
  assumes "inv s" "inv t" "\<forall>v. pol v u \<longrightarrow> same v s t"
  shows "\<forall>v. pol v u \<longrightarrow> same v (run as s) (run (purge u as) t)"
  using assms
proof (induction as arbitrary: s t)
  case Nil then show ?case by (simp add: purge_def)
next
  case (Cons a as)
  from Cons.prems(3) have "same Ctl s t" using pol_ctl by blast
  then have c: "ctl s = ctl t" by (simp add: same_def)
  show ?case
  proof (cases "pol (actor a) u")
    case True
    have "\<forall>v. pol v u \<longrightarrow> same v (step a s) (step a t)"
      using step_consistent[OF Cons.prems(1,2) c] Cons.prems(3) True by blast
    with Cons.IH[of "step a s" "step a t"] Cons.prems True show ?thesis
      by (simp add: purge_def inv_step)
  next
    case False
    have "\<forall>v. pol v u \<longrightarrow> same v (step a s) t"
    proof (intro allI impI)
      fix v assume "pol v u"
      then have "\<not> pol (actor a) v" using False pol_trans by blast
      then have "same v s (step a s)" using local_respect[OF Cons.prems(1)] by blast
      with Cons.prems(3) \<open>pol v u\<close> show "same v (step a s) t" using same_trans by blast
    qed
    with Cons.IH[of "step a s" t] Cons.prems False show ?thesis
      by (simp add: purge_def inv_step)
  qed
qed

text \<open>The main theorem of L2: what a domain observes after any run is what it observes after the
  same run with every step removed that may not flow to it. In particular, nothing a pod of one
  owner does, directly or by DMA, is visible to a pod of another owner, the node VM or Ctl, even
  though pods, channels and device assignments change at runtime.\<close>

theorem confidentiality:
  "u \<noteq> Ctl \<Longrightarrow> view (run as s0) u = view (run (purge u as) s0) u"
  "ctl (run as s0) = ctl (run (purge u as) s0)"
proof -
  have pre: "\<forall>v. pol v u \<longrightarrow> same v s0 s0" by (simp add: same_def)
  have all: "\<forall>v. pol v u \<longrightarrow> same v (run as s0) (run (purge u as) s0)"
    using unwinding[OF inv_s0 inv_s0 pre] .
  then have "same Ctl (run as s0) (run (purge u as) s0)" using pol_ctl by blast
  then show "ctl (run as s0) = ctl (run (purge u as) s0)" by (simp add: same_def)
  from all have su: "same u (run as s0) (run (purge u as) s0)" using pol_refl by blast
  show "u \<noteq> Ctl \<Longrightarrow> view (run as s0) u = view (run (purge u as) s0) u"
    using su by (simp add: same_def)
qed

text \<open>D22, P2e: a channel joins a pod only with domains of its own group, so in particular a
  node VM never shares a frame with a pod of another owner. When the pod's frames are taken back,
  the channel goes with them (\<open>Unshare\<close> wipes and unmaps it).\<close>

theorem nodevm_own_group:
  assumes "shared (run as s0) f = Some (d, e)" "{d, e} = {Pod p, NodeVM q}"
  shows "grp (Pod p) = grp (NodeVM q)"
proof -
  have "pol d e" using invariants[of as] assms(1) unfolding inv_def by blast
  moreover have "d \<noteq> Ctl" "e \<noteq> Ctl" using invariants[of as] assms(1) unfolding inv_def by blast+
  ultimately have "grp d = grp e" by (auto simp: pol_def)
  then show ?thesis using assms(2) by (auto simp: doubleton_eq_iff)
qed

text \<open>The same, stated for owners: removing all steps of the domains of one owner changes
  nothing that a domain of another owner observes.\<close>

theorem owner_separation:
  assumes "u \<noteq> Ctl" "\<forall>a \<in> set bs. actor a \<noteq> Ctl \<and> grp (actor a) \<noteq> grp u"
  shows "view (run (as @ bs @ cs) s0) u = view (run (as @ cs) s0) u"
proof -
  have "purge u bs = []" using assms by (auto simp: purge_def pol_def filter_empty_conv)
  then have "purge u (as @ bs @ cs) = purge u (as @ cs)" by (simp add: purge_def)
  then show ?thesis using confidentiality(1)[OF assms(1), of "as @ bs @ cs"]
                          confidentiality(1)[OF assms(1), of "as @ cs"] by simp
qed

end

end
