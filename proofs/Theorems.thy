(* The control-plane statements of docs/SPEC.md section 7, proven for the model in Cluster.thy. *)

theory Theorems
  imports Cluster
begin

lemmas step_defs = owner_step_def create_step_def update_step_def delete_step_def
  exec_step_def mark_def

section \<open>One entry at a time\<close>

text \<open>O1c: an object changes only through an Owner entry for it, signed by its owner's key
  (for a create: the key that becomes its owner).\<close>
lemma obj_change:
  assumes "accept_entry P S e = Some S'" "obj S' x \<noteq> obj S x"
  shows "\<exists>a k. e = Owner a k \<and> aobj a = x \<and>
     (case obj S x of None \<Rightarrow> (\<exists>y. obj S' x = Some y \<and> okey y = k) | Some y \<Rightarrow> okey y = k)"
  using assms
  by (cases e) (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)

text \<open>O1b, one step: a deleted object stays exactly as it is.\<close>
lemma dead_stays:
  assumes "accept_entry P S e = Some S'" "obj S x = Some y" "\<not> live y"
  shows "obj S' x = Some y"
  using assms
  by (cases e) (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)

lemma obj_stays:
  assumes "accept_entry P S e = Some S'" "obj S x = Some y"
  shows "\<exists>y'. obj S' x = Some y' \<and> okey y' = okey y \<and> ver y \<le> ver y' \<and>
     (keep_kind P \<longrightarrow> kind (cont y') = kind (cont y)) \<and>
     (is_appr (cont y) \<longrightarrow> cont y' = cont y) \<and> (live y' \<longrightarrow> live y)"
  using assms
  by (cases e) (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)

text \<open>An accepted update or delete of x moves x past the version it named.\<close>
lemma change_moves:
  assumes "accept_entry P S (Owner a k) = Some S'" "aop a = Update c \<or> aop a = Delete"
  shows "\<exists>y y'. obj S (aobj a) = Some y \<and> live y \<and> obj S' (aobj a) = Some y' \<and>
     (ver y' > ver y \<or> \<not> live y')"
  using assms
  by (auto simp: step_defs split: op.splits option.splits if_splits)

text \<open>O11a, one step: an object whose owner key is not kc is created only while a live
  OwnerAdmission names that key.\<close>
lemma create_admitted:
  assumes "accept_entry P S e = Some S'" "obj S x = None" "obj S' x = Some y" "okey y \<noteq> kc P"
  shows "admitted S (okey y)"
  using assms
  by (cases e) (auto simp: step_defs create_ok_def
      split: op.splits option.splits if_splits prod.splits content.splits)

section \<open>Reachable states\<close>

definition reach :: "params \<Rightarrow> state set" where
  "reach P = {S. \<exists>L. (L, S) \<in> logs P}"

definition step :: "params \<Rightarrow> state \<Rightarrow> state \<Rightarrow> bool" where
  "step P S S' \<longleftrightarrow> (\<exists>e. accept_entry P S e = Some S')"

text \<open>O1b: once deleted, an object is never live again, in any later state.\<close>
theorem O1b:
  assumes "(step P)\<^sup>*\<^sup>* S S'" "obj S x = Some y" "\<not> live y"
  shows "obj S' x = Some y"
  using assms by (induction rule: rtranclp_induct) (auto simp: step_def dest: dead_stays)

lemma later_obj:
  assumes "(step P)\<^sup>*\<^sup>* S S'" "obj S x = Some y"
  shows "\<exists>y'. obj S' x = Some y' \<and> okey y' = okey y \<and> ver y \<le> ver y' \<and>
     (keep_kind P \<longrightarrow> kind (cont y') = kind (cont y)) \<and>
     (is_appr (cont y) \<longrightarrow> cont y' = cont y) \<and> (live y' \<longrightarrow> live y)"
  using assms
proof (induction rule: rtranclp_induct)
  case base then show ?case by auto
next
  case (step S1 S2)
  then obtain y1 where y1: "obj S1 x = Some y1" "okey y1 = okey y" "ver y \<le> ver y1"
    "keep_kind P \<longrightarrow> kind (cont y1) = kind (cont y)" "is_appr (cont y) \<longrightarrow> cont y1 = cont y"
    "live y1 \<longrightarrow> live y" by blast
  from step(2) obtain e where "accept_entry P S1 e = Some S2" by (auto simp: Theorems.step_def)
  from obj_stays[OF this y1(1)] y1 show ?case by force
qed

lemma kind_spec: "kind c = kind c' \<Longrightarrow> (spec_of c = None) = (spec_of c' = None)"
  by (cases c; cases c') auto

lemma logs_step: "(L, S) \<in> logs P \<Longrightarrow> S \<in> reach P"
  by (auto simp: reach_def)

section \<open>Invariants of the log state\<close>

text \<open>Instances point to existing Pods or Deployments, at a version they have passed;
  placements and starts point to instances; each exec request names one instance.\<close>
definition inv_struct :: "params \<Rightarrow> state \<Rightarrow> bool" where
  "inv_struct P S \<longleftrightarrow> finite (dom (inst S)) \<and>
    (\<forall>p s v sp. inst S p = Some (s, v, sp) \<longrightarrow>
       (\<exists>x. obj S s = Some x \<and> v \<le> ver x \<and> spec_of (cont x) \<noteq> None)) \<and>
    (\<forall>p n. placed S p = Some n \<longrightarrow> p \<in> dom (inst S)) \<and>
    (\<forall>p n. started S p = Some n \<longrightarrow> placed S p = Some n) \<and>
    (\<forall>r p. (r, p) \<in> execs S \<longrightarrow> r \<in> used S \<and> p \<in> dom (inst S)) \<and>
    (\<forall>r p p'. (r, p) \<in> execs S \<longrightarrow> (r, p') \<in> execs S \<longrightarrow> p = p')"

lemma inv_struct_init: "inv_struct P init"
  by (simp add: inv_struct_def init_def)

section \<open>What each entry changes\<close>

definition same_rest :: "state \<Rightarrow> state \<Rightarrow> bool" where
  "same_rest S S' \<longleftrightarrow> inst S' = inst S \<and> retired S' = retired S \<and> placed S' = placed S \<and>
    started S' = started S \<and> membs S' = membs S \<and> conn S' = conn S \<and>
    began S' = began S \<and> cur S' = cur S \<and> sused S' = sused S \<and> holder S' = holder S \<and> fprint S' = fprint S"

lemma create_frame: "create_step P S a k k' c = Some S' \<Longrightarrow>
    same_rest S S' \<and> used S' = insert (aid a) (used S) \<and> execs S' = execs S"
  by (auto simp: create_step_def mark_def same_rest_def split: if_splits)

lemma update_frame: "update_step P S a k c = Some S' \<Longrightarrow>
    same_rest S S' \<and> used S' = insert (aid a) (used S) \<and> execs S' = execs S"
  by (auto simp: update_step_def mark_def same_rest_def split: if_splits option.splits)

lemma delete_frame: "delete_step S a k = Some S' \<Longrightarrow>
    same_rest S S' \<and> used S' = insert (aid a) (used S) \<and> execs S' = execs S"
  by (auto simp: delete_step_def mark_def same_rest_def split: if_splits option.splits)

lemma exec_frame: "exec_step S a k p = Some S' \<Longrightarrow>
    same_rest S S' \<and> used S' = insert (aid a) (used S) \<and>
    execs S' = insert (aid a, p) (execs S) \<and> p \<in> dom (inst S) \<and> obj S' = obj S"
  by (auto simp: exec_step_def mark_def same_rest_def split: if_splits option.splits prod.splits)

lemma owner_frame:
  assumes "accept_entry P S (Owner a k) = Some S'"
  shows "same_rest S S' \<and> used S' = insert (aid a) (used S) \<and> aid a \<notin> used S \<and>
    (execs S' = execs S \<or> (\<exists>p. aop a = Exec p \<and> execs S' = insert (aid a, p) (execs S) \<and>
       p \<in> dom (inst S)))"
proof -
  have u: "aid a \<notin> used S" using assms by (auto simp: owner_step_def split: if_splits)
  show ?thesis
  proof (cases "aop a")
    case (Create k' c)
    then show ?thesis using u assms create_frame by (auto simp: owner_step_def)
  next
    case (Update c)
    then show ?thesis using u assms update_frame by (auto simp: owner_step_def)
  next
    case Delete
    then show ?thesis using u assms delete_frame by (auto simp: owner_step_def)
  next
    case (Exec p)
    then show ?thesis using u assms exec_frame by (fastforce simp: owner_step_def)
  qed
qed

lemma instance_frame:
  assumes "accept_entry P S (Instance p s) = Some S'"
  shows "\<exists>x sp. inst S p = None \<and> obj S s = Some x \<and> live x \<and> spec_of (cont x) = Some sp \<and>
    \<not> is_group (cont x) \<and> (no_alone P \<longrightarrow> group_of (cont x) = None) \<and>
    card (active S s (ver x)) < limit (cont x) \<and> S' = S\<lparr>inst := (inst S)(p \<mapsto> (s, ver x, sp))\<rparr>"
  using assms by (auto split: option.splits if_splits prod.splits)

lemma group_frame:
  assumes "accept_entry P S (GroupInstance g s M) = Some S'"
  shows "\<exists>x sp. inst S g = None \<and> obj S s = Some x \<and> live x \<and> spec_of (cont x) = Some sp \<and>
    is_group (cont x) \<and> card (active S s (ver x)) < limit (cont x) \<and>
    distinct (map fst M) \<and> length M \<le> max_members (cont x) \<and>
    (\<forall>(m, w) \<in> set M. current S m w \<and> names S m s) \<and>
    S' = S\<lparr>inst := (inst S)(g \<mapsto> (s, ver x, sp)), membs := (membs S)(g := map_of M)\<rparr>"
  using assms by (simp split: option.splits if_splits)

lemma member_frame:
  assumes "accept_entry P S (Member m g n bs) = Some S'"
  shows "\<exists>s v sp y. inst S g = Some (s, v, sp) \<and> obj S m = Some y \<and> live y \<and> names S m s \<and>
    desired P S n g \<and> here P S n bs g \<and> membs S g m = None \<and>
    (\<forall>x. obj S s = Some x \<longrightarrow> card (dom (membs S g)) < max_members (cont x)) \<and>
    (\<forall>r \<in> conn S g. joined P S g r) \<and>
    S' = S\<lparr>membs := (membs S)(g := (membs S g)(m \<mapsto> ver y))\<rparr>"
  using assms by (simp split: option.splits if_splits prod.splits)

lemma place_frame:
  assumes "accept_entry P S (Place p n) = Some S'"
  shows "\<exists>s v sp. inst S p = Some (s, v, sp) \<and> p \<notin> retired S \<and> placed S p = None \<and>
    node_ok S n \<and> load S n + res sp \<le> cap P n \<and> S' = S\<lparr>placed := (placed S)(p \<mapsto> n)\<rparr>"
  using assms by (auto split: option.splits if_splits prod.splits)

lemma retire_frame:
  assumes "accept_entry P S (Retire p) = Some S'"
  shows "p \<in> dom (inst S) \<and> p \<notin> retired S \<and> S' = S\<lparr>retired := insert p (retired S)\<rparr>"
  using assms by (auto split: if_splits)

lemma started_frame:
  assumes "accept_entry P S (Started p n bs) = Some S'"
  shows "desired P S n p \<and> started S p = None \<and> (in_session P \<longrightarrow> cur S n = Some bs) \<and>
    S' = S\<lparr>started := (started S)(p \<mapsto> n), began := (began S)(p \<mapsto> bs)\<rparr>"
  using assms by (auto split: if_splits)

lemma connected_frame:
  assumes "accept_entry P S (Connected p r n bs) = Some S'"
  shows "joined P S p r \<and> (connect_wanted P \<longrightarrow> desired P S n p) \<and> here P S n bs p \<and>
    (one_holder P \<longrightarrow> is_vol S r \<longrightarrow> holder S r = None \<or> holder S r = Some (n, bs)) \<and>
    S' = S\<lparr>conn := (conn S)(p := insert r (conn S p)),
            holder := (if is_vol S r then (holder S)(r \<mapsto> (n, bs)) else holder S)\<rparr>"
  using assms by (simp split: if_split_asm)

lemma admitted_frame:
  assumes "accept_entry P S (Admitted h bs) = Some S'" 
  shows "node_ok S h \<and> bs \<notin> sused S \<and> S' = S\<lparr>cur := (cur S)(h \<mapsto> bs), sused := insert bs (sused S)\<rparr>"
  using assms by (simp split: if_split_asm)

lemma flushed_frame:
  assumes "accept_entry P S (Flushed v n bs f) = Some S'"
  shows "(one_holder P \<longrightarrow> holder S v = Some (n, bs) \<and> node_ok S n \<and> cur S n = Some bs) \<and>
    S' = S\<lparr>fprint := (fprint S)(v \<mapsto> f)\<rparr>"
  using assms by (simp split: if_split_asm)

lemma detached_frame:
  assumes "accept_entry P S (Detached v n bs z) = Some S'"
  shows "holder S v = Some (n, bs) \<and> (\<forall>p. v \<in> conn S p \<longrightarrow> p \<in> retired S) \<and>
    z = (\<not> (node_ok S n \<and> cur S n = Some bs)) \<and> S' = S\<lparr>holder := (holder S)(v := None)\<rparr>"
  using assms by (simp split: if_split_asm)

lemma inv_struct_step:
  assumes I: "inv_struct P S" and kk: "keep_kind P" and e: "accept_entry P S e = Some S'"
  shows "inv_struct P S'"
proof (cases e)
  case (Owner a k)
  note f = owner_frame[OF e[unfolded Owner]]
  have o: "\<And>x y. obj S x = Some y \<Longrightarrow> \<exists>y'. obj S' x = Some y' \<and> ver y \<le> ver y' \<and>
      kind (cont y') = kind (cont y)"
  proof -
    fix x y assume "obj S x = Some y"
    from obj_stays[OF e this] kk obtain y' where "obj S' x = Some y'" "ver y \<le> ver y'"
      "kind (cont y') = kind (cont y)" by auto
    then show "\<exists>y'. obj S' x = Some y' \<and> ver y \<le> ver y' \<and> kind (cont y') = kind (cont y)" by blast
  qed
  have i1: "\<forall>p s v sp. inst S' p = Some (s, v, sp) \<longrightarrow>
       (\<exists>x. obj S' s = Some x \<and> v \<le> ver x \<and> spec_of (cont x) \<noteq> None)"
  proof (intro allI impI)
    fix p s v sp assume "inst S' p = Some (s, v, sp)"
    with f have "inst S p = Some (s, v, sp)" by (simp add: same_rest_def)
    then obtain x where x: "obj S s = Some x" "v \<le> ver x" "spec_of (cont x) \<noteq> None"
      using I unfolding inv_struct_def by blast
    from o[OF x(1)] obtain y' where y': "obj S' s = Some y'" "ver x \<le> ver y'"
      "kind (cont y') = kind (cont x)" by blast
    have "spec_of (cont y') \<noteq> None" using kind_spec[OF y'(3)] x(3) by simp
    then show "\<exists>x. obj S' s = Some x \<and> v \<le> ver x \<and> spec_of (cont x) \<noteq> None"
      using y' x(2) by auto
  qed
  have sr: "inst S' = inst S" "placed S' = placed S" "started S' = started S"
    "used S' = insert (aid a) (used S)" "aid a \<notin> used S"
    using f unfolding same_rest_def by auto
  have I1: "\<forall>r p. (r, p) \<in> execs S \<longrightarrow> r \<in> used S \<and> p \<in> dom (inst S)"
   and I2: "\<forall>r p p'. (r, p) \<in> execs S \<longrightarrow> (r, p') \<in> execs S \<longrightarrow> p = p'"
    using I unfolding inv_struct_def by blast+
  have ex: "\<forall>r p. (r, p) \<in> execs S' \<longrightarrow> r \<in> used S' \<and> p \<in> dom (inst S')"
  proof (intro allI impI)
    fix r p assume rp: "(r, p) \<in> execs S'"
    from f have "execs S' = execs S \<or> (\<exists>q. execs S' = insert (aid a, q) (execs S) \<and> q \<in> dom (inst S))"
      by blast
    then show "r \<in> used S' \<and> p \<in> dom (inst S')"
    proof
      assume "execs S' = execs S" with rp I1 sr show ?thesis by auto
    next
      assume "\<exists>q. execs S' = insert (aid a, q) (execs S) \<and> q \<in> dom (inst S)"
      then obtain q where "execs S' = insert (aid a, q) (execs S)" "q \<in> dom (inst S)" by blast
      with rp I1 sr show ?thesis by auto
    qed
  qed
  have un: "\<forall>r p p'. (r, p) \<in> execs S' \<longrightarrow> (r, p') \<in> execs S' \<longrightarrow> p = p'"
  proof (intro allI impI)
    fix r p p' assume rp: "(r, p) \<in> execs S'" "(r, p') \<in> execs S'"
    from f have "execs S' = execs S \<or> (\<exists>q. execs S' = insert (aid a, q) (execs S))" by blast
    then show "p = p'"
    proof
      assume "execs S' = execs S" with rp I2 show ?thesis by auto
    next
      assume "\<exists>q. execs S' = insert (aid a, q) (execs S)"
      then obtain q where q: "execs S' = insert (aid a, q) (execs S)" by blast
      have nr: "(aid a, z) \<notin> execs S" for z using I1 sr(5) by blast
      show ?thesis
      proof (cases "r = aid a")
        case True with rp q nr show ?thesis by auto
      next
        case False with rp q I2 show ?thesis by auto
      qed
    qed
  qed
  have fin: "finite (dom (inst S'))" using I sr unfolding inv_struct_def by simp
  have pl: "\<forall>p n. placed S' p = Some n \<longrightarrow> p \<in> dom (inst S')"
   and stt: "\<forall>p n. started S' p = Some n \<longrightarrow> placed S' p = Some n"
    using I sr unfolding inv_struct_def by simp_all
  show ?thesis unfolding inv_struct_def by (intro conjI fin i1 pl stt ex un)
next
  case (Instance p s)
  then obtain x sp where f: "inst S p = None" "obj S s = Some x" "spec_of (cont x) = Some sp"
    "S' = S\<lparr>inst := (inst S)(p \<mapsto> (s, ver x, sp))\<rparr>"
    using instance_frame e by blast
  show ?thesis using I f unfolding inv_struct_def by (auto simp: domIff)
next
  case (Place p n)
  then obtain s v sp where f: "inst S p = Some (s, v, sp)" "placed S p = None"
    "S' = S\<lparr>placed := (placed S)(p \<mapsto> n)\<rparr>"
    using place_frame e by blast
  have "started S p = None" using I f(2) unfolding inv_struct_def by (cases "started S p") auto
  show ?thesis using I f unfolding inv_struct_def by auto
next
  case (Retire p)
  then show ?thesis using I retire_frame[of P S p S'] e unfolding inv_struct_def by auto
next
  case (Started p n bs)
  then have f: "desired P S n p" "S' = S\<lparr>started := (started S)(p \<mapsto> n), began := (began S)(p \<mapsto> bs)\<rparr>"
    using started_frame e by blast+
  show ?thesis using I f unfolding inv_struct_def desired_def by auto
next
  case (GroupInstance g s M)
  then obtain x sp where f: "inst S g = None" "obj S s = Some x" "spec_of (cont x) = Some sp"
    "S' = S\<lparr>inst := (inst S)(g \<mapsto> (s, ver x, sp)), membs := (membs S)(g := map_of M)\<rparr>"
    using group_frame e by blast
  show ?thesis using I f unfolding inv_struct_def by (auto simp: domIff)
next
  case (Member m g n bs)
  then obtain z where "S' = S\<lparr>membs := z\<rparr>" using member_frame e by blast
  then show ?thesis using I unfolding inv_struct_def by simp
next
  case (Connected p r n bs)
  then obtain z h where "S' = S\<lparr>conn := z, holder := h\<rparr>" using connected_frame e by blast
  then show ?thesis using I unfolding inv_struct_def by simp
next
  case (Admitted h bs) with admitted_frame[OF e[unfolded Admitted]] I show ?thesis unfolding inv_struct_def by simp
next
  case (Flushed v n bs f) with flushed_frame[OF e[unfolded Flushed]] I show ?thesis unfolding inv_struct_def by simp
next
  case (Detached v n bs f) with detached_frame[OF e[unfolded Detached]] I show ?thesis unfolding inv_struct_def by simp
qed

lemma inv_struct_logs: "(L, S) \<in> logs P \<Longrightarrow> keep_kind P \<Longrightarrow> inv_struct P S"
  by (induction rule: logs.induct) (auto intro: inv_struct_init inv_struct_step)

section \<open>Positions in the log\<close>

lemma logs_reach_step: "(L, S) \<in> logs P \<Longrightarrow> (step P)\<^sup>*\<^sup>* init S"
proof (induction rule: logs.induct)
  case nil then show ?case by simp
next
  case (snoc L S e S')
  have "step P S S'" using snoc.hyps(2) unfolding step_def by blast
  with snoc.IH show ?case by (rule rtranclp.rtrancl_into_rtrancl)
qed

lemma logs_det: "(L, S1) \<in> logs P \<Longrightarrow> (L, S2) \<in> logs P \<Longrightarrow> S1 = S2"
proof (induction arbitrary: S2 rule: logs.induct)
  case nil
  from nil show ?case by (cases rule: logs.cases) simp_all
next
  case (snoc L S e S')
  note IH = snoc.IH and acc = snoc.hyps(2)
  from snoc.prems show ?case
  proof (cases rule: logs.cases)
    case nil then show ?thesis by simp
  next
    case (snoc L' S1 e')
    then have "L' = L" "e' = e" by simp_all
    with snoc have "(L, S1) \<in> logs P" "accept_entry P S1 e = Some S2" by simp_all
    with IH acc show ?thesis by simp
  qed
qed

lemma logs_prefix: "(L @ M, S) \<in> logs P \<Longrightarrow> \<exists>S0. (L, S0) \<in> logs P \<and> (step P)\<^sup>*\<^sup>* S0 S"
proof (induction M arbitrary: S rule: rev_induct)
  case Nil then show ?case by auto
next
  case (snoc e M)
  from snoc.prems have "((L @ M) @ [e], S) \<in> logs P" by simp
  then obtain S1 where "(L @ M, S1) \<in> logs P" "accept_entry P S1 e = Some S"
    by (cases rule: logs.cases) auto
  moreover from snoc.IH[OF \<open>(L @ M, S1) \<in> logs P\<close>] obtain S0 where
    "(L, S0) \<in> logs P" "(step P)\<^sup>*\<^sup>* S0 S1" by blast
  moreover have "step P S1 S" using \<open>accept_entry P S1 e = Some S\<close> by (auto simp: step_def)
  ultimately have "(L, S0) \<in> logs P" "(step P)\<^sup>*\<^sup>* S0 S"
    by (auto intro: rtranclp.rtrancl_into_rtrancl)
  then show ?case by blast
qed

text \<open>States at positions of one log are ordered like the positions.\<close>
lemma ordered:
  assumes "(take a L, A) \<in> logs P" "(take b L, B) \<in> logs P" "a \<le> b"
  shows "(step P)\<^sup>*\<^sup>* A B"
proof -
  have "take a (take b L) = take a L" using assms(3) by (simp add: min_def)
  then have "take b L = take a L @ drop a (take b L)"
    using append_take_drop_id[of a "take b L"] by simp
  with assms(2) have "(take a L @ drop a (take b L), B) \<in> logs P" by simp
  from logs_prefix[OF this] obtain S0 where "(take a L, S0) \<in> logs P" "(step P)\<^sup>*\<^sup>* S0 B"
    by blast
  with assms(1) logs_det show ?thesis by blast
qed

text \<open>Every position k of a valid log was accepted in the state of the log before it
  (state(L[0..k)) in the specification).\<close>
lemma position:
  assumes "(L, S) \<in> logs P" "k < length L"
  shows "\<exists>Sk Sk'. (take k L, Sk) \<in> logs P \<and> accept_entry P Sk (L ! k) = Some Sk' \<and>
    (take (Suc k) L, Sk') \<in> logs P"
proof -
  have "(take (Suc k) L @ drop (Suc k) L, S) \<in> logs P" using assms(1) by simp
  from logs_prefix[OF this] obtain S1 where s1: "(take (Suc k) L, S1) \<in> logs P" by blast
  have "take (Suc k) L = take k L @ [L ! k]" using assms(2) by (simp add: take_Suc_conv_app_nth)
  with s1 have "(take k L @ [L ! k], S1) \<in> logs P" by simp
  then obtain Sk where "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some S1"
    by (cases rule: logs.cases) auto
  with s1 show ?thesis by blast
qed

lemma logs_take: "(L, S) \<in> logs P \<Longrightarrow> k \<le> length L \<Longrightarrow> \<exists>Sk. (take k L, Sk) \<in> logs P"
proof (cases "k = length L")
  case True then show "(L, S) \<in> logs P \<Longrightarrow> ?thesis" by auto
next
  case False then show "(L, S) \<in> logs P \<Longrightarrow> k \<le> length L \<Longrightarrow> ?thesis"
    using position[of L S P k] by auto
qed

section \<open>O1: one signature, one action\<close>

definition aids :: "entry list \<Rightarrow> aid set" where
  "aids L = {aid a | a k. Owner a k \<in> set L}"

lemma aids_snoc: "aids (L @ [e]) = (case e of Owner a k \<Rightarrow> insert (aid a) (aids L) | _ \<Rightarrow> aids L)"
  by (auto simp: aids_def split: entry.splits)

lemma used_step:
  assumes e: "accept_entry P S e = Some S'"
  shows "used S' = (case e of Owner a k \<Rightarrow> insert (aid a) (used S) | _ \<Rightarrow> used S)"
proof (cases e)
  case (Owner a k) with owner_frame[OF e[unfolded Owner]] show ?thesis by simp
next
  case (Instance q s) with instance_frame[OF e[unfolded Instance]] show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF e[unfolded Member]] show ?thesis by auto
next
  case (Place q n) with place_frame[OF e[unfolded Place]] show ?thesis by auto
next
  case (Retire q) with retire_frame[OF e[unfolded Retire]] show ?thesis by auto
next
  case (Started q n bs) with started_frame[OF e[unfolded Started]] show ?thesis by auto
next
  case (Connected q r n bs) with connected_frame[OF e[unfolded Connected]] show ?thesis by auto
next
  case (Admitted h bs) with admitted_frame[OF e[unfolded Admitted]] show ?thesis by auto
next
  case (Flushed v n bs f) with flushed_frame[OF e[unfolded Flushed]] show ?thesis by auto
next
  case (Detached v n bs f) with detached_frame[OF e[unfolded Detached]] show ?thesis by auto
qed

lemma used_aids: "(L, S) \<in> logs P \<Longrightarrow> used S = aids L"
proof (induction rule: logs.induct)
  case nil then show ?case by (simp add: init_def aids_def)
next
  case (snoc L S e S')
  then show ?case using used_step[OF snoc.hyps(2)] aids_snoc[of L e] by (simp split: entry.splits)
qed

text \<open>O1a: no action ID appears twice in the log, whatever the network replays.\<close>
theorem O1a:
  assumes "(L, S) \<in> logs P" "i < j" "j < length L" "L ! i = Owner a k" "L ! j = Owner b k'"
  shows "aid a \<noteq> aid b"
proof -
  from position[OF assms(1,3)] obtain Sj Sj' where
    j: "(take j L, Sj) \<in> logs P" "accept_entry P Sj (L ! j) = Some Sj'" by blast
  have "take j L ! i = Owner a k" "i < length (take j L)" using assms(2,3,4) by auto
  then have "Owner a k \<in> set (take j L)" by (metis nth_mem)
  then have "aid a \<in> used Sj" using used_aids[OF j(1)] by (auto simp: aids_def)
  moreover have "aid b \<notin> used Sj" using owner_frame j(2) assms(5) by auto
  ultimately show ?thesis by auto
qed

section \<open>O5, O9 and rule 8: no start or connection after a committed delete or update (D9, D13)\<close>

lemma inst_stays:
  assumes e: "accept_entry P S e = Some S'" and z: "inst S p = Some z"
  shows "inst S' p = Some z"
proof (cases e)
  case (Owner a k) then show ?thesis using owner_frame e z by (simp add: same_rest_def)
next
  case (Instance q s) with instance_frame[OF e[unfolded Instance]] z show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] z show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF e[unfolded Member]] z show ?thesis by auto
next
  case (Place q n) then show ?thesis using place_frame[OF e[unfolded Place]] z by auto
next
  case (Retire q) then show ?thesis using retire_frame[OF e[unfolded Retire]] z by auto
next
  case (Started q n bs) then show ?thesis using started_frame[OF e[unfolded Started]] z by auto
next
  case (Connected q r n bs) then show ?thesis using connected_frame[OF e[unfolded Connected]] z by auto
next
  case (Admitted h bs) then show ?thesis using admitted_frame[OF e[unfolded Admitted]] z by auto
next
  case (Flushed v n bs f) then show ?thesis using flushed_frame[OF e[unfolded Flushed]] z by auto
next
  case (Detached v n bs f) then show ?thesis using detached_frame[OF e[unfolded Detached]] z by auto
qed

lemma later_inst: "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> inst S p = Some z \<Longrightarrow> inst S' p = Some z"
  by (induction rule: rtranclp_induct) (auto simp: step_def dest: inst_stays)

text \<open>If the source of instance p is deleted or updated at position j, after p was created
  from it, then p is not desired in the state at any later position.\<close>
lemma not_desired_after_change:
  assumes L: "(L, S) \<in> logs P"
    and i: "i < length L" "L ! i = Instance p s \<or> L ! i = GroupInstance p s M"
    and j: "i < j" "j < length L" "L ! j = Owner a key" "aobj a = s"
           "aop a = Update c \<or> aop a = Delete"
    and k: "j < k" "(take k L, Sk) \<in> logs P"
  shows "\<not> desired P Sk n p"
proof
  assume des: "desired P Sk n p"
  from position[OF L i(1)] obtain Si Si' where
    pi: "accept_entry P Si (L ! i) = Some Si'" "(take (Suc i) L, Si') \<in> logs P" by auto
  from i(2) have "\<exists>x sp. inst Si' p = Some (s, ver x, sp) \<and> obj Si' s = Some x"
  proof
    assume "L ! i = Instance p s"
    with pi(1) have "accept_entry P Si (Instance p s) = Some Si'" by simp
    from instance_frame[OF this] show ?thesis by auto
  next
    assume "L ! i = GroupInstance p s M"
    with pi(1) have "accept_entry P Si (GroupInstance p s M) = Some Si'" by simp
    from group_frame[OF this] show ?thesis by auto
  qed
  then obtain x sp where
    x: "inst Si' p = Some (s, ver x, sp)" "obj Si' s = Some x" by blast
  from position[OF L j(2)] j(3) obtain Sj Sj' where
    pj: "(take j L, Sj) \<in> logs P" "accept_entry P Sj (Owner a key) = Some Sj'"
        "(take (Suc j) L, Sj') \<in> logs P" by auto
  have o1: "(step P)\<^sup>*\<^sup>* Si' Sj" using ordered[OF pi(2) pj(1)] j(1) by simp
  have o2: "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(3) k(2)] k(1) by simp
  have "step P Sj Sj'" using pj(2) unfolding step_def by blast
  with o1 have "(step P)\<^sup>*\<^sup>* Si' Sj'" by (rule rtranclp.rtrancl_into_rtrancl)
  then have o3: "(step P)\<^sup>*\<^sup>* Si' Sk" using o2 by (rule rtranclp_trans)
  from later_obj[OF o1 x(2)] obtain y where y: "obj Sj s = Some y" "ver x \<le> ver y" by blast
  from change_moves[OF pj(2) j(5)] j(4) y(1) obtain y' where
    y': "obj Sj' s = Some y'" "ver y < ver y' \<or> \<not> live y'" by auto
  have "inst Sk p = Some (s, ver x, sp)" using later_inst[OF o3 x(1)] .
  with des obtain z where z: "obj Sk s = Some z" "live z" "ver z = ver x"
    unfolding desired_def by auto
  from y'(2) show False
  proof
    assume "ver y < ver y'"
    from later_obj[OF o2 y'(1)] z(1) have "ver y' \<le> ver z" by auto
    with \<open>ver y < ver y'\<close> y(2) z(3) show False by simp
  next
    assume "\<not> live y'"
    from O1b[OF o2 y'(1) this] z \<open>\<not> live y'\<close> show False by simp
  qed
qed

text \<open>Once a delete or an update is committed, the instances made from the old version are never
  started again: every Started entry for them comes before it.\<close>
theorem no_start_after_change:
  assumes L: "(L, S) \<in> logs P"
    and i: "i < length L" "L ! i = Instance p s"
    and j: "i < j" "j < length L" "L ! j = Owner a key" "aobj a = s"
           "aop a = Update c \<or> aop a = Delete"
    and k: "k < length L" "L ! k = Started p n bs"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(3) k(2) by auto
  ultimately have kj: "j < k" by simp
  from position[OF L k(1)] k(2) obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (Started p n bs) = Some Sk'" by auto
  from started_frame[OF pk(2)] have "desired P Sk n p" by simp
  with not_desired_after_change[OF L i(1) disjI1[OF i(2)] j kj pk(1)] show False by blast
qed

text \<open>The same for connections (D13): after a committed delete or update of its source, an
  instance is never connected to a network or volume again.\<close>
theorem no_connect_after_change:
  assumes L: "(L, S) \<in> logs P" and cw: "connect_wanted P"
    and i: "i < length L" "L ! i = Instance p s"
    and j: "i < j" "j < length L" "L ! j = Owner a key" "aobj a = s"
           "aop a = Update c \<or> aop a = Delete"
    and k: "k < length L" "L ! k = Connected p r n bs"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(3) k(2) by auto
  ultimately have kj: "j < k" by simp
  from position[OF L k(1)] k(2) obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (Connected p r n bs) = Some Sk'" by auto
  from connected_frame[OF pk(2)] cw have "desired P Sk n p" by simp
  with not_desired_after_change[OF L i(1) disjI1[OF i(2)] j kj pk(1)] show False by blast
qed

text \<open>A retired instance stays retired, so it is neither started nor connected again.\<close>
lemma retired_stays:
  assumes e: "accept_entry P S e = Some S'" and z: "p \<in> retired S"
  shows "p \<in> retired S'"
proof (cases e)
  case (Owner a k) then show ?thesis using owner_frame e z by (simp add: same_rest_def)
next
  case (Instance q s) with instance_frame[OF e[unfolded Instance]] z show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] z show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF e[unfolded Member]] z show ?thesis by auto
next
  case (Place q n) then show ?thesis using place_frame[OF e[unfolded Place]] z by auto
next
  case (Retire q) then show ?thesis using retire_frame[OF e[unfolded Retire]] z by auto
next
  case (Started q n bs) then show ?thesis using started_frame[OF e[unfolded Started]] z by auto
next
  case (Connected q r n bs) then show ?thesis using connected_frame[OF e[unfolded Connected]] z by auto
next
  case (Admitted h bs) then show ?thesis using admitted_frame[OF e[unfolded Admitted]] z by auto
next
  case (Flushed v n bs f) then show ?thesis using flushed_frame[OF e[unfolded Flushed]] z by auto
next
  case (Detached v n bs f) then show ?thesis using detached_frame[OF e[unfolded Detached]] z by auto
qed

lemma later_retired: "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> p \<in> retired S \<Longrightarrow> p \<in> retired S'"
  by (induction rule: rtranclp_induct) (auto simp: step_def dest: retired_stays)

theorem nothing_after_retire:
  assumes L: "(L, S) \<in> logs P"
    and j: "j < length L" "L ! j = Retire p"
    and k: "k < length L" "L ! k = Started p n bs \<or> connect_wanted P \<and> L ! k = Connected p r n bs"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(2) k(2) by auto
  ultimately have kj: "j < k" by simp
  from position[OF L j(1)] j(2) obtain Sj Sj' where
    pj: "accept_entry P Sj (Retire p) = Some Sj'" "(take (Suc j) L, Sj') \<in> logs P" by auto
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  from k(2) have "desired P Sk n p"
  proof
    assume "L ! k = Started p n bs"
    with pk(2) started_frame show ?thesis by metis
  next
    assume "connect_wanted P \<and> L ! k = Connected p r n bs"
    with pk(2) connected_frame show ?thesis by metis
  qed
  then have "p \<notin> retired Sk" unfolding desired_def by blast
  moreover have "p \<in> retired Sj'" using retire_frame[OF pj(1)] by simp
  moreover have "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(2) pk(1)] kj by simp
  ultimately show False using later_retired by blast
qed

section \<open>O11 and the signers of approvals\<close>

text \<open>Who owns what: admissions and node approvals are owned by the cluster owner; each key is
  admitted at most once and never the cluster owner's key; the cluster owner owns nothing else;
  a use approval is owned by the owner of the network or volume it names.\<close>
definition inv_own :: "params \<Rightarrow> state \<Rightarrow> bool" where
  "inv_own P S \<longleftrightarrow>
    (\<forall>u x k. obj S u = Some x \<longrightarrow> cont x = COwner k \<longrightarrow> k \<in> admits S \<and> okey x = kc P) \<and>
    (\<forall>u1 u2 x1 x2 k. obj S u1 = Some x1 \<longrightarrow> obj S u2 = Some x2 \<longrightarrow> cont x1 = COwner k \<longrightarrow>
       cont x2 = COwner k \<longrightarrow> u1 = u2) \<and>
    kc P \<notin> admits S \<and>
    (\<forall>u x. obj S u = Some x \<longrightarrow> okey x = kc P \<longrightarrow> kind (cont x) \<in> {5, 6}) \<and>
    (\<forall>u x h. obj S u = Some x \<longrightarrow> cont x = CNode h \<longrightarrow> okey x = kc P) \<and>
    (\<forall>u z r t q. obj S u = Some z \<longrightarrow> cont z = CUse r t q \<longrightarrow>
       (\<exists>y. obj S r = Some y \<and> is_res (cont y) \<and> okey y = okey z))"

lemma inv_own_init: "inv_own P init" by (simp add: inv_own_def init_def)

lemma admitted_admits: "inv_own P S \<Longrightarrow> admitted S k \<Longrightarrow> k \<in> admits S"
  by (auto simp: inv_own_def admitted_def)

lemma inv_own_create:
  assumes I: "inv_own P S" and nk: "no_kc_admit P" and e: "create_step P S a k k' c = Some S'"
  shows "inv_own P S'"
proof -
  let ?o = "aobj a" and ?x = "\<lparr>okey = k, ver = 0, live = True, cont = c\<rparr>"
  from e have new: "obj S ?o = None" "k = k'" "create_ok P S k c"
    and o': "obj S' = (obj S)(?o \<mapsto> ?x)"
    and a': "admits S' = (case c of COwner k'' \<Rightarrow> insert k'' (admits S) | _ \<Rightarrow> admits S)"
    by (auto simp: create_step_def mark_def split: if_splits)
  note I' = I[unfolded inv_own_def]
  have "kc P \<notin> admits S" using I' by simp
  then have kcna: "\<not> admitted S (kc P)" using admitted_admits[OF I] by blast
  have nr: "\<forall>u z r t q. obj S u = Some z \<longrightarrow> cont z = CUse r t q \<longrightarrow> r \<noteq> ?o"
    using I' new(1) by fastforce
  show ?thesis
  proof (cases c)
    case (COwner k2)
    with new have c: "k = kc P" "k2 \<notin> admits S" "k2 \<noteq> kc P"
      using nk by (auto simp: create_ok_def)
    show ?thesis unfolding inv_own_def using I' new(1) c COwner o' a'
      by (auto split: if_splits) (metis option.distinct(1))+
  next
    case (CNode h)
    with new have "k = kc P" by (auto simp: create_ok_def)
    then show ?thesis unfolding inv_own_def using I' new(1) CNode o' a'
      by (auto split: if_splits) (metis option.distinct(1))+
  next
    case (CUse r t q)
    with new obtain y where y: "obj S r = Some y" "is_res (cont y)" "okey y = k" "admitted S k"
      by (auto simp: create_ok_def)
    then have "k \<noteq> kc P" using kcna by auto
    moreover have "r \<noteq> ?o" using y(1) new(1) by auto
    ultimately show ?thesis unfolding inv_own_def using I' new(1) CUse o' a' y
      by (auto split: if_splits) (metis option.distinct(1))+
  qed (use new kcna nr I' o' a' in \<open>auto simp: create_ok_def inv_own_def split: if_splits\<close>)
qed

lemma kind_appr: "kind c = kind c' \<Longrightarrow> is_appr c = is_appr c'"
  by (cases c; cases c') auto

lemma kind_res: "kind c = kind c' \<Longrightarrow> is_res c = is_res c'"
  by (cases c; cases c') auto

lemma kind56: "kind c \<in> {5, 6} \<Longrightarrow> is_appr c"
  by (cases c) auto

lemma kind56_cases: "kind c \<in> {5, 6} \<Longrightarrow> (\<exists>h. c = CNode h) \<or> (\<exists>k. c = COwner k)"
  by (cases c) auto

lemma inv_own_update:
  assumes I: "inv_own P S" and kk: "keep_kind P" and e: "update_step P S a k c = Some S'"
  shows "inv_own P S'"
proof -
  let ?o = "aobj a"
  from e obtain x where x: "obj S ?o = Some x" "\<not> is_appr (cont x)" "kind c = kind (cont x)"
    and S': "S' = (mark S a)\<lparr>obj := (obj S)(?o \<mapsto> x\<lparr>ver := Suc (ver x), cont := c\<rparr>)\<rparr>"
    using kk unfolding update_step_def by (cases "obj S ?o") (auto split: if_splits)
  then have o': "obj S' = (obj S)(?o \<mapsto> x\<lparr>ver := Suc (ver x), cont := c\<rparr>)"
    and a': "admits S' = admits S" by (simp_all add: mark_def)
  note I' = I[unfolded inv_own_def]
  have na: "\<not> is_appr c" using x kind_appr by metis
  have rs: "is_res c = is_res (cont x)" using x(3) kind_res by metis
  have nk: "okey x \<noteq> kc P" using I' x(1,2) kind56 by blast
  have nc: "\<forall>k. c \<noteq> COwner k" "\<forall>h. c \<noteq> CNode h" "\<forall>r t q. c \<noteq> CUse r t q" using na by auto
  have nx: "\<forall>k. cont x \<noteq> COwner k" "\<forall>h. cont x \<noteq> CNode h" "\<forall>r t q. cont x \<noteq> CUse r t q"
    using x(2) by auto
  show ?thesis unfolding inv_own_def
  proof (intro conjI allI impI)
    fix u y k assume "obj S' u = Some y" "cont y = COwner k"
    then show "k \<in> admits S'" using I' o' a' nc by (auto split: if_splits)
  next
    fix u y k assume "obj S' u = Some y" "cont y = COwner k"
    then show "okey y = kc P" using I' o' a' nc by (auto split: if_splits)
  next
    fix u1 u2 x1 x2 k assume "obj S' u1 = Some x1" "obj S' u2 = Some x2"
      "cont x1 = COwner k" "cont x2 = COwner k"
    then show "u1 = u2" using I' o' nc by (auto split: if_splits)
  next
    show "kc P \<notin> admits S'" using I' a' by simp
  next
    fix u y assume "obj S' u = Some y" "okey y = kc P"
    then show "kind (cont y) \<in> {5, 6}" using I' o' nk by (auto split: if_splits)
  next
    fix u y h assume "obj S' u = Some y" "cont y = CNode h"
    then show "okey y = kc P" using I' o' nc by (auto split: if_splits)
  next
    fix u z r t q assume z: "obj S' u = Some z" "cont z = CUse r t q"
    then have "u \<noteq> ?o" "obj S u = Some z" using o' nc by (auto split: if_splits)
    with z(2) I' obtain y where "obj S r = Some y" "is_res (cont y)" "okey y = okey z" by blast
    then show "\<exists>y. obj S' r = Some y \<and> is_res (cont y) \<and> okey y = okey z"
      using o' x(1) rs by (cases "r = ?o") auto
  qed
qed

lemma inv_own_delete:
  assumes I: "inv_own P S" and e: "delete_step S a k = Some S'"
  shows "inv_own P S'"
proof -
  let ?o = "aobj a"
  from e obtain x where x: "obj S ?o = Some x"
    and S': "S' = (mark S a)\<lparr>obj := (obj S)(?o \<mapsto> x\<lparr>live := False\<rparr>)\<rparr>"
    unfolding delete_step_def by (cases "obj S ?o") (auto split: if_splits)
  then have o': "obj S' = (obj S)(?o \<mapsto> x\<lparr>live := False\<rparr>)" and a': "admits S' = admits S"
    by (simp_all add: mark_def)
  note I' = I[unfolded inv_own_def]
  show ?thesis unfolding inv_own_def
  proof (intro conjI allI impI)
    fix u y k assume "obj S' u = Some y" "cont y = COwner k"
    then show "k \<in> admits S'" using I' o' a' x by (auto split: if_splits)
  next
    fix u y k assume "obj S' u = Some y" "cont y = COwner k"
    then show "okey y = kc P" using I' o' a' x by (auto split: if_splits)
  next
    fix u1 u2 x1 x2 k assume "obj S' u1 = Some x1" "obj S' u2 = Some x2"
      "cont x1 = COwner k" "cont x2 = COwner k"
    then show "u1 = u2" using I' o' x by (auto split: if_splits)
  next
    show "kc P \<notin> admits S'" using I' a' by simp
  next
    fix u y assume u: "obj S' u = Some y" "okey y = kc P"
    show "kind (cont y) \<in> {5, 6}"
    proof (cases "u = ?o")
      case True
      with u o' have "y = x\<lparr>live := False\<rparr>" by simp
      with u(2) have "okey x = kc P" by simp
      with I' x(1) have "kind (cont x) \<in> {5, 6}" by blast
      with \<open>y = x\<lparr>live := False\<rparr>\<close> show ?thesis by simp
    next
      case False with u o' I' show ?thesis by auto
    qed
  next
    fix u y h assume "obj S' u = Some y" "cont y = CNode h"
    then show "okey y = kc P" using I' o' x by (auto split: if_splits)
  next
    fix u z r t q assume z: "obj S' u = Some z" "cont z = CUse r t q"
    then obtain z0 where z0: "obj S u = Some z0" "cont z0 = CUse r t q" "okey z0 = okey z"
      using o' x by (auto split: if_splits)
    with I' obtain y where "obj S r = Some y" "is_res (cont y)" "okey y = okey z" by force
    then show "\<exists>y. obj S' r = Some y \<and> is_res (cont y) \<and> okey y = okey z"
      using o' x by (cases "r = ?o") auto
  qed
qed

lemma obj_admits_step:
  assumes "accept_entry P S e = Some S'" "\<forall>a k. e \<noteq> Owner a k"
  shows "obj S' = obj S \<and> admits S' = admits S"
proof (cases e)
  case (Owner a k) then show ?thesis using assms(2) by blast
next
  case (Instance q s) with instance_frame[OF assms(1)[unfolded Instance]] show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF assms(1)[unfolded GroupInstance]] show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF assms(1)[unfolded Member]] show ?thesis by auto
next
  case (Place q n) with place_frame[OF assms(1)[unfolded Place]] show ?thesis by auto
next
  case (Retire q) with retire_frame[OF assms(1)[unfolded Retire]] show ?thesis by auto
next
  case (Started q n bs) with started_frame[OF assms(1)[unfolded Started]] show ?thesis by auto
next
  case (Connected q r n bs) with connected_frame[OF assms(1)[unfolded Connected]] show ?thesis by auto
next
  case (Admitted h bs) with admitted_frame[OF assms(1)[unfolded Admitted]] show ?thesis by auto
next
  case (Flushed v n bs f) with flushed_frame[OF assms(1)[unfolded Flushed]] show ?thesis by auto
next
  case (Detached v n bs f) with detached_frame[OF assms(1)[unfolded Detached]] show ?thesis by auto
qed

lemma inv_own_step:
  assumes I: "inv_own P S" and kk: "keep_kind P" and nk: "no_kc_admit P"
    and e: "accept_entry P S e = Some S'"
  shows "inv_own P S'"
proof (cases "\<exists>a k. e = Owner a k")
  case True
  then obtain a k where ek: "e = Owner a k" by blast
  with e have ow: "owner_step P S a k = Some S'" by simp
  show ?thesis
  proof (cases "aop a")
    case (Create k' c) with ow show ?thesis
      using inv_own_create[OF I nk] by (simp add: owner_step_def split: if_splits)
  next
    case (Update c) with ow show ?thesis
      using inv_own_update[OF I kk] by (simp add: owner_step_def split: if_splits)
  next
    case Delete with ow show ?thesis
      using inv_own_delete[OF I] by (simp add: owner_step_def split: if_splits)
  next
    case (Exec p)
    with ow have "exec_step S a k p = Some S'" by (simp add: owner_step_def split: if_splits)
    then have "obj S' = obj S" "admits S' = admits S" using exec_frame[of S a k p S']
      by (auto simp: exec_step_def mark_def split: option.splits if_splits prod.splits)
    with I show ?thesis by (simp add: inv_own_def)
  qed
next
  case False
  with obj_admits_step[OF e] I show ?thesis by (simp add: inv_own_def)
qed

lemma inv_own_logs: "(L, S) \<in> logs P \<Longrightarrow> keep_kind P \<Longrightarrow> no_kc_admit P \<Longrightarrow> inv_own P S"
  by (induction rule: logs.induct) (auto intro: inv_own_init inv_own_step)

text \<open>O11b and O11c, in every reachable state: each key is admitted by at most one
  OwnerAdmission, ever, and never the cluster owner's key; everything the cluster owner's key
  owns is a NodeApproval or an OwnerAdmission.\<close>
theorem O11:
  assumes "(L, S) \<in> logs P" "keep_kind P" "no_kc_admit P"
  shows "obj S u1 = Some x1 \<Longrightarrow> obj S u2 = Some x2 \<Longrightarrow> cont x1 = COwner k \<Longrightarrow>
           cont x2 = COwner k \<Longrightarrow> u1 = u2"
    and "\<not> admitted S (kc P)"
    and "obj S u = Some x \<Longrightarrow> okey x = kc P \<Longrightarrow> (\<exists>h. cont x = CNode h) \<or> (\<exists>k. cont x = COwner k)"
proof -
  have I: "inv_own P S" using inv_own_logs[OF assms] .
  show "obj S u1 = Some x1 \<Longrightarrow> obj S u2 = Some x2 \<Longrightarrow> cont x1 = COwner k \<Longrightarrow>
           cont x2 = COwner k \<Longrightarrow> u1 = u2" using I unfolding inv_own_def by blast
  have "kc P \<notin> admits S" using I unfolding inv_own_def by simp
  then show "\<not> admitted S (kc P)" using admitted_admits[OF I] by blast
  have k56: "\<And>u x. obj S u = Some x \<Longrightarrow> okey x = kc P \<Longrightarrow> kind (cont x) \<in> {5, 6}"
    using I unfolding inv_own_def by simp
  show "obj S u = Some x \<Longrightarrow> okey x = kc P \<Longrightarrow> (\<exists>h. cont x = CNode h) \<or> (\<exists>k. cont x = COwner k)"
    using k56 kind56_cases by blast
qed

section \<open>Facts about the log that the node agents rely on\<close>

text \<open>What a single entry changes, for any entry: one lemma per field the node agents use.\<close>
lemma entry_frame:
  assumes e: "accept_entry P S e = Some S'"
  shows "obj S' = obj S \<or> (\<exists>a k. e = Owner a k)"
    and "started S' = started S \<or> (\<exists>p n bs. e = Started p n bs \<and> started S p = None \<and>
           started S' = (started S)(p \<mapsto> n))"
    and "execs S' = execs S \<or> (\<exists>a k p. e = Owner a k \<and> aop a = Exec p \<and>
           execs S' = insert (aid a, p) (execs S))"
proof -
  have "(obj S' = obj S \<or> (\<exists>a k. e = Owner a k)) \<and>
    (started S' = started S \<or> (\<exists>p n bs. e = Started p n bs \<and> started S p = None \<and>
           started S' = (started S)(p \<mapsto> n))) \<and>
    (execs S' = execs S \<or> (\<exists>a k p. e = Owner a k \<and> aop a = Exec p \<and>
           execs S' = insert (aid a, p) (execs S)))"
  proof (cases e)
    case (Owner a k) with owner_frame[OF e[unfolded Owner]] show ?thesis
      by (auto simp: same_rest_def)
  next
    case (Instance q s) with instance_frame[OF e[unfolded Instance]] show ?thesis by auto
  next
    case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] show ?thesis by auto
  next
    case (Member m g n bs) with member_frame[OF e[unfolded Member]] show ?thesis by auto
  next
    case (Place q m) with place_frame[OF e[unfolded Place]] show ?thesis by auto
  next
    case (Retire q) with retire_frame[OF e[unfolded Retire]] show ?thesis by auto
  next
    case (Started q m bs) with started_frame[OF e[unfolded Started]] show ?thesis by auto
  next
    case (Connected q r m bs) with connected_frame[OF e[unfolded Connected]] show ?thesis by auto
  next
    case (Admitted h bs) with admitted_frame[OF e[unfolded Admitted]] show ?thesis by auto
  next
    case (Flushed v n bs f) with flushed_frame[OF e[unfolded Flushed]] show ?thesis by auto
  next
    case (Detached v n bs f) with detached_frame[OF e[unfolded Detached]] show ?thesis by auto
  qed
  then show "obj S' = obj S \<or> (\<exists>a k. e = Owner a k)"
    and "started S' = started S \<or> (\<exists>p n bs. e = Started p n bs \<and> started S p = None \<and>
           started S' = (started S)(p \<mapsto> n))"
    and "execs S' = execs S \<or> (\<exists>a k p. e = Owner a k \<and> aop a = Exec p \<and>
           execs S' = insert (aid a, p) (execs S))" by blast+
qed

lemma started_step: "accept_entry P S e = Some S' \<Longrightarrow> started S p = Some n \<Longrightarrow> started S' p = Some n"
  using entry_frame(2) by fastforce

lemma execs_step: "accept_entry P S e = Some S' \<Longrightarrow> execs S \<subseteq> execs S'"
  using entry_frame(3) by fastforce

text \<open>A start recorded in the state, and an accepted exec request, are entries of the log.\<close>
lemma started_log: "(L, S) \<in> logs P \<Longrightarrow> started S p = Some n \<Longrightarrow>
    \<exists>k < length L. \<exists>bs. L ! k = Started p n bs"
proof (induction arbitrary: n rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  show ?case
  proof (cases "started S p = Some n")
    case True with snoc.IH show ?thesis by (auto simp: nth_append intro: less_SucI)
  next
    case False
    from entry_frame(2)[OF snoc.hyps(2)] False snoc.prems obtain bs where "e = Started p n bs"
      by (auto split: if_splits)
    then show ?thesis by (intro exI[of _ "length L"]) simp
  qed
qed

lemma execs_log: "(L, S) \<in> logs P \<Longrightarrow> (r, p) \<in> execs S \<Longrightarrow>
    \<exists>k < length L. \<exists>a key. L ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p"
proof (induction rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  show ?case
  proof (cases "(r, p) \<in> execs S")
    case True with snoc.IH show ?thesis by (auto simp: nth_append intro: less_SucI)
  next
    case False
    from entry_frame(3)[OF snoc.hyps(2)] False snoc.prems
    have "\<exists>a key. e = Owner a key \<and> aid a = r \<and> aop a = Exec p" by auto
    then show ?thesis by (intro exI[of _ "length L"]) auto
  qed
qed

section \<open>The node agents\<close>

fun is_del :: "aid \<Rightarrow> event \<Rightarrow> bool" where
  "is_del r (Deliver n p x) = (x = r)" | "is_del r _ = False"

fun pos_of :: "event \<Rightarrow> nat option" where
  "pos_of (Connect n p r k) = Some k" | "pos_of (Admit n b k) = Some k"
| "pos_of (Add n g m k) = Some k" | "pos_of _ = None"

text \<open>The session an instance was started in never changes.\<close>
lemma began_step:
  assumes e: "accept_entry P S e = Some S'"
    and p: "started S p = Some n" "began S p = Some b"
  shows "began S' p = Some b"
proof (cases e)
  case (Owner a k) with owner_frame[OF e[unfolded Owner]] p show ?thesis by (simp add: same_rest_def)
next
  case (Instance q s) with instance_frame[OF e[unfolded Instance]] p show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] p show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF e[unfolded Member]] p show ?thesis by auto
next
  case (Place q n) with place_frame[OF e[unfolded Place]] p show ?thesis by auto
next
  case (Retire q) with retire_frame[OF e[unfolded Retire]] p show ?thesis by auto
next
  case (Started q n bs) with started_frame[OF e[unfolded Started]] p show ?thesis by auto
next
  case (Connected q r n bs) with connected_frame[OF e[unfolded Connected]] p show ?thesis by auto
next
  case (Admitted h bs) with admitted_frame[OF e[unfolded Admitted]] p show ?thesis by auto
next
  case (Flushed v n bs f) with flushed_frame[OF e[unfolded Flushed]] p show ?thesis by auto
next
  case (Detached v n bs f) with detached_frame[OF e[unfolded Detached]] p show ?thesis by auto
qed

lemma started_entry_sets:
  assumes "accept_entry P S e = Some S'" "started S p = None" "started S' p = Some n"
  shows "\<exists>bs. e = Started p n bs \<and> began S' p = Some bs"
proof -
  from entry_frame(2)[OF assms(1)] assms(2,3) obtain bs where E: "e = Started p n bs"
    by (auto split: if_splits)
  from started_frame[OF assms(1)[unfolded E]] E show ?thesis by simp
qed

text \<open>A start recorded in the state is an entry of the log, with its session.\<close>
lemma began_log: "(L, S) \<in> logs P \<Longrightarrow> started S p = Some n \<Longrightarrow>
    \<exists>k < length L. \<exists>bs. L ! k = Started p n bs \<and> began S p = Some bs"
proof (induction arbitrary: n rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  show ?case
  proof (cases "started S p")
    case None
    from started_entry_sets[OF snoc.hyps(2) None snoc.prems] show ?thesis
      by (intro exI[of _ "length L"]) auto
  next
    case (Some m)
    with started_step[OF snoc.hyps(2) Some] snoc.prems have "m = n" by simp
    with snoc.IH[of n] Some obtain k bs where
      k: "k < length L" "L ! k = Started p n bs" "began S p = Some bs" by auto
    from began_step[OF snoc.hyps(2) Some k(3)] k(1,2) show ?thesis
      by (intro exI[of _ k]) (auto simp: nth_append)
  qed
qed

text \<open>Every event follows its entry. This needs no assumption about sessions.\<close>
definition inv_runs :: "params \<Rightarrow> sys \<Rightarrow> bool" where
  "inv_runs P s \<longleftrightarrow> (log s, st s) \<in> logs P \<and>
    (\<forall>n p. (n, p) \<in> running s \<longrightarrow> started (st s) p = Some n) \<and>
    (\<forall>ev t. (ev, t) \<in> set (evs s) \<longrightarrow> t \<le> length (log s)) \<and>
    (\<forall>n p b t. (Start n p b, t) \<in> set (evs s) \<longrightarrow>
       (\<exists>k < t. \<exists>bs. log s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b))) \<and>
    (\<forall>n p r t. (Deliver n p r, t) \<in> set (evs s) \<longrightarrow>
       started (st s) p = Some n \<and> (r, p) \<in> execs (st s) \<and>
       (\<exists>k < t. \<exists>a key. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p)) \<and>
    (\<forall>n p r k t. (Connect n p r k, t) \<in> set (evs s) \<longrightarrow>
       k < t \<and> (\<exists>bs. log s ! k = Connected p r n bs)) \<and>
    (\<forall>n b k t. (Admit n b k, t) \<in> set (evs s) \<longrightarrow> k < t \<and> log s ! k = Admitted n b)"

lemma filter_none: "\<forall>x \<in> set xs. \<not> Q x \<Longrightarrow> length (filter Q xs) = 0"
  by (simp add: filter_empty_conv)

lemma inv_runsD:
  assumes "inv_runs P s"
  shows "(log s, st s) \<in> logs P"
    and "\<And>n p. (n, p) \<in> running s \<Longrightarrow> started (st s) p = Some n"
    and "\<And>ev t. (ev, t) \<in> set (evs s) \<Longrightarrow> t \<le> length (log s)"
    and "\<And>n p b t. (Start n p b, t) \<in> set (evs s) \<Longrightarrow>
       \<exists>k < t. \<exists>bs. log s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b)"
    and "\<And>n p r t. (Deliver n p r, t) \<in> set (evs s) \<Longrightarrow>
       started (st s) p = Some n \<and> (r, p) \<in> execs (st s) \<and>
       (\<exists>k < t. \<exists>a key. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p)"
    and "\<And>n p r k t. (Connect n p r k, t) \<in> set (evs s) \<Longrightarrow> k < t \<and> (\<exists>bs. log s ! k = Connected p r n bs)"
    and "\<And>n b k t. (Admit n b k, t) \<in> set (evs s) \<Longrightarrow> k < t \<and> log s ! k = Admitted n b"
  using assms unfolding inv_runs_def by auto

lemma inv_runsI:
  assumes "(log s, st s) \<in> logs P"
    and "\<And>n p. (n, p) \<in> running s \<Longrightarrow> started (st s) p = Some n"
    and "\<And>ev t. (ev, t) \<in> set (evs s) \<Longrightarrow> t \<le> length (log s)"
    and "\<And>n p b t. (Start n p b, t) \<in> set (evs s) \<Longrightarrow>
       \<exists>k < t. \<exists>bs. log s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b)"
    and "\<And>n p r t. (Deliver n p r, t) \<in> set (evs s) \<Longrightarrow>
       started (st s) p = Some n \<and> (r, p) \<in> execs (st s) \<and>
       (\<exists>k < t. \<exists>a key. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p)"
    and "\<And>n p r k t. (Connect n p r k, t) \<in> set (evs s) \<Longrightarrow> k < t \<and> (\<exists>bs. log s ! k = Connected p r n bs)"
    and "\<And>n b k t. (Admit n b k, t) \<in> set (evs s) \<Longrightarrow> k < t \<and> log s ! k = Admitted n b"
  shows "inv_runs P s"
  using assms unfolding inv_runs_def by blast

lemma inv_runs_append:
  assumes I: "inv_runs P s" and e: "accept_entry P (st s) e = Some S'"
  shows "inv_runs P (s\<lparr>log := log s @ [e], st := S'\<rparr>)" (is "inv_runs P ?s")
proof -
  note D = inv_runsD[OF I]
  have nth: "\<And>k t. k < t \<Longrightarrow> t \<le> length (log s) \<Longrightarrow> (log s @ [e]) ! k = log s ! k"
    by (simp add: nth_append)
  have st: "\<And>p n. started (st s) p = Some n \<Longrightarrow> started S' p = Some n" using started_step[OF e] .
  have ex: "execs (st s) \<subseteq> execs S'" using execs_step[OF e] .
  show ?thesis
  proof (rule inv_runsI)
    show "(log ?s, st ?s) \<in> logs P" using logs.snoc[OF D(1) e] by simp
  next
    fix n p assume "(n, p) \<in> running ?s" then show "started (st ?s) p = Some n" using D(2) st by simp
  next
    fix ev t assume "(ev, t) \<in> set (evs ?s)" then show "t \<le> length (log ?s)" using D(3) by fastforce
  next
    fix n p b t assume "(Start n p b, t) \<in> set (evs ?s)"
    then have a: "(Start n p b, t) \<in> set (evs s)" by simp
    from D(4)[OF a] nth[OF _ D(3)[OF a]]
    show "\<exists>k<t. \<exists>bs. log ?s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b)" by auto
  next
    fix n p r t assume "(Deliver n p r, t) \<in> set (evs ?s)"
    then have a: "(Deliver n p r, t) \<in> set (evs s)" by simp
    from D(5)[OF a] nth[OF _ D(3)[OF a]] st ex
    show "started (st ?s) p = Some n \<and> (r, p) \<in> execs (st ?s) \<and>
       (\<exists>k<t. \<exists>a key. log ?s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p)" by auto
  next
    fix n p r k t assume "(Connect n p r k, t) \<in> set (evs ?s)"
    then have a: "(Connect n p r k, t) \<in> set (evs s)" by simp
    from D(6)[OF a] nth[OF _ D(3)[OF a]] show "k < t \<and> (\<exists>bs. log ?s ! k = Connected p r n bs)" by auto
  next
    fix n b k t assume "(Admit n b k, t) \<in> set (evs ?s)"
    then have a: "(Admit n b k, t) \<in> set (evs s)" by simp
    from D(7)[OF a] nth[OF _ D(3)[OF a]] show "k < t \<and> log ?s ! k = Admitted n b" by auto
  qed
qed

lemma inv_runs_init: "inv_runs P sys0"
  by (simp add: inv_runs_def sys0_def logs.nil)

lemma inv_runs_step:
  assumes "s \<in> runs P" shows "inv_runs P s"
  using assms
proof (induction rule: runs.induct)
  case r0 then show ?case by (rule inv_runs_init)
next
  case (append s e S') then show ?case using inv_runs_append by blast
next
  case (reboot s b n)
  note D = inv_runsD[OF reboot.IH]
  show ?case by (rule inv_runsI) (use D in auto)
next
  case (start s p n b)
  note D = inv_runsD[OF start.IH]
  from began_log[OF D(1) start.hyps(2)] obtain k bs where
    k: "k < length (log s)" "log s ! k = Started p n bs" "began (st s) p = Some bs" by blast
  have "in_session P \<longrightarrow> bs = b" using start.hyps(4) k(3) by auto
  with k have k': "\<exists>k < length (log s). \<exists>bs. log s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b)" by blast
  show ?case by (rule inv_runsI) (use D k' start.hyps(2) in auto)
next
  case (kill s n p)
  note D = inv_runsD[OF kill.IH]
  show ?case by (rule inv_runsI) (use D in auto)
next
  case (guest_end s n g m)
  note D = inv_runsD[OF guest_end.IH]
  show ?case by (rule inv_runsI) (use D in auto)
next
  case (add s k m g n b)
  note D = inv_runsD[OF add.IH]
  show ?case by (rule inv_runsI) (use D add.hyps in auto)
next
  case (deliver s n p r)
  note D = inv_runsD[OF deliver.IH]
  have stp: "started (st s) p = Some n" using D(2) deliver.hyps(2) .
  from execs_log[OF D(1) deliver.hyps(3)] have
    k: "\<exists>k < length (log s). \<exists>a key. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p" .
  show ?case by (rule inv_runsI) (use D k stp deliver.hyps(3) in auto)
next
  case (connect s k p r n b)
  note D = inv_runsD[OF connect.IH]
  show ?case by (rule inv_runsI) (use D connect.hyps in auto)
next
  case (admit s k n b)
  note D = inv_runsD[OF admit.IH]
  show ?case by (rule inv_runsI) (use D admit.hyps in auto)
qed

section \<open>At most once, across reboots (D17)\<close>

lemma boot_known: "s \<in> runs P \<Longrightarrow> boot s n = Some b \<Longrightarrow> b \<in> boots s"
  by (induction arbitrary: n b rule: runs.induct) (auto simp: sys0_def split: if_splits)

lemma start_boot: "s \<in> runs P \<Longrightarrow> (Start n p b, t) \<in> set (evs s) \<Longrightarrow> b \<in> boots s"
  by (induction arbitrary: n p b t rule: runs.induct) (auto simp: sys0_def dest: boot_known)

lemma running_boot:
  "s \<in> runs P \<Longrightarrow> in_session P \<Longrightarrow> (n, p) \<in> running s \<Longrightarrow> began (st s) p = Some b \<Longrightarrow> b \<in> boots s"
proof (induction arbitrary: n p b rule: runs.induct)
  case (append s e S')
  note R = inv_runsD[OF inv_runs_step[OF append.hyps(1)]]
  from append.prems(2) have r: "(n, p) \<in> running s" by simp
  from began_log[OF R(1) R(2)[OF r]] obtain c where c: "began (st s) p = Some c" by blast
  with began_step[OF append.hyps(2) R(2)[OF r] c] append.prems(3) append.IH[OF append.prems(1) r] show ?case
    by simp
qed (auto simp: sys0_def dest: boot_known)

lemma deliver_boot:
  "s \<in> runs P \<Longrightarrow> in_session P \<Longrightarrow> (Deliver n p r, t) \<in> set (evs s) \<Longrightarrow> began (st s) p = Some b \<Longrightarrow>
   b \<in> boots s"
proof (induction arbitrary: n p r t b rule: runs.induct)
  case (append s e S')
  note R = inv_runsD[OF inv_runs_step[OF append.hyps(1)]]
  from append.prems(2) have r: "(Deliver n p r, t) \<in> set (evs s)" by simp
  from R(5)[OF r] have st: "started (st s) p = Some n" by blast
  from began_log[OF R(1) st] obtain c where c: "began (st s) p = Some c" by blast
  with began_step[OF append.hyps(2) st c] append.prems(3) append.IH[OF append.prems(1) r] show ?case
    by simp
next
  case (deliver s m q r')
  then show ?case using running_boot[OF deliver.hyps(1)] by auto
qed (auto simp: sys0_def)

text \<open>An agent remembers what it did since its last boot. What an earlier boot did is out of
  reach: it belongs to a session that this node, and every other, never has again.\<close>
definition gone :: "sys \<Rightarrow> node \<Rightarrow> sess \<Rightarrow> bool" where
  "gone s n b \<longleftrightarrow> b \<in> boots s \<and> boot s n \<noteq> Some b"

definition inv_once :: "sys \<Rightarrow> bool" where
  "inv_once s \<longleftrightarrow>
    (\<forall>n b. boot s n = Some b \<longrightarrow> b \<in> boots s) \<and>
    (\<forall>n p. (n, p) \<in> running s \<longrightarrow> (\<exists>b. boot s n = Some b \<and> began (st s) p = Some b)) \<and>
    (\<forall>n p b t. (Start n p b, t) \<in> set (evs s) \<longrightarrow> started (st s) p = Some n \<and>
       began (st s) p = Some b \<and> ((n, p) \<in> acted s \<or> gone s n b)) \<and>
    (\<forall>n p r t. (Deliver n p r, t) \<in> set (evs s) \<longrightarrow>
       (\<exists>b. began (st s) p = Some b \<and> ((n, r) \<in> delivered s \<or> gone s n b))) \<and>
    (\<forall>k. k \<in> consumed s \<longrightarrow> k < length (log s) \<and>
       (\<forall>n b. at_sess (log s ! k) = Some (n, b) \<longrightarrow> b \<in> boots s)) \<and>
    (\<forall>ev t k. (ev, t) \<in> set (evs s) \<longrightarrow> pos_of ev = Some k \<longrightarrow> k < length (log s) \<and>
       (k \<in> consumed s \<or> (\<exists>n b. at_sess (log s ! k) = Some (n, b) \<and> gone s n b))) \<and>
    (\<forall>p. length (filter (\<lambda>x. is_start p (fst x)) (evs s)) \<le> 1) \<and>
    (\<forall>r. length (filter (\<lambda>x. is_del r (fst x)) (evs s)) \<le> 1) \<and>
    (\<forall>k. length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1)"

lemma inv_onceD:
  assumes "inv_once s"
  shows "\<And>n b. boot s n = Some b \<Longrightarrow> b \<in> boots s"
    and "\<And>n p. (n, p) \<in> running s \<Longrightarrow> \<exists>b. boot s n = Some b \<and> began (st s) p = Some b"
    and "\<And>n p b t. (Start n p b, t) \<in> set (evs s) \<Longrightarrow> started (st s) p = Some n \<and>
       began (st s) p = Some b \<and> ((n, p) \<in> acted s \<or> gone s n b)"
    and "\<And>n p r t. (Deliver n p r, t) \<in> set (evs s) \<Longrightarrow>
       \<exists>b. began (st s) p = Some b \<and> ((n, r) \<in> delivered s \<or> gone s n b)"
    and "\<And>k. k \<in> consumed s \<Longrightarrow> k < length (log s) \<and>
       (\<forall>n b. at_sess (log s ! k) = Some (n, b) \<longrightarrow> b \<in> boots s)"
    and "\<And>ev t k. (ev, t) \<in> set (evs s) \<Longrightarrow> pos_of ev = Some k \<Longrightarrow> k < length (log s) \<and>
       (k \<in> consumed s \<or> (\<exists>n b. at_sess (log s ! k) = Some (n, b) \<and> gone s n b))"
    and "\<And>p. length (filter (\<lambda>x. is_start p (fst x)) (evs s)) \<le> 1"
    and "\<And>r. length (filter (\<lambda>x. is_del r (fst x)) (evs s)) \<le> 1"
    and "\<And>k. length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
  using assms unfolding inv_once_def by blast+

lemma inv_onceI:
  assumes "\<And>n b. boot s n = Some b \<Longrightarrow> b \<in> boots s"
    and "\<And>n p. (n, p) \<in> running s \<Longrightarrow> \<exists>b. boot s n = Some b \<and> began (st s) p = Some b"
    and "\<And>n p b t. (Start n p b, t) \<in> set (evs s) \<Longrightarrow> started (st s) p = Some n \<and>
       began (st s) p = Some b \<and> ((n, p) \<in> acted s \<or> gone s n b)"
    and "\<And>n p r t. (Deliver n p r, t) \<in> set (evs s) \<Longrightarrow>
       \<exists>b. began (st s) p = Some b \<and> ((n, r) \<in> delivered s \<or> gone s n b)"
    and "\<And>k. k \<in> consumed s \<Longrightarrow> k < length (log s) \<and>
       (\<forall>n b. at_sess (log s ! k) = Some (n, b) \<longrightarrow> b \<in> boots s)"
    and "\<And>ev t k. (ev, t) \<in> set (evs s) \<Longrightarrow> pos_of ev = Some k \<Longrightarrow> k < length (log s) \<and>
       (k \<in> consumed s \<or> (\<exists>n b. at_sess (log s ! k) = Some (n, b) \<and> gone s n b))"
    and "\<And>p. length (filter (\<lambda>x. is_start p (fst x)) (evs s)) \<le> 1"
    and "\<And>r. length (filter (\<lambda>x. is_del r (fst x)) (evs s)) \<le> 1"
    and "\<And>k. length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
  shows "inv_once s"
  using assms unfolding inv_once_def by blast

text \<open>Acting on an entry of the current session that this boot has not acted on.\<close>
lemma fresh_pos:
  assumes I: "inv_once s" and k: "k \<notin> consumed s"
    and b: "\<And>n b. at_sess (log s ! k) = Some (n, b) \<Longrightarrow> boot s n = Some b"
  shows "length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) = 0"
proof (rule filter_none, rule ballI, rule notI)
  fix x assume x: "x \<in> set (evs s)" "pos_of (fst x) = Some k"
  then have "(fst x, snd x) \<in> set (evs s)" by simp
  from inv_onceD(6)[OF I this x(2)] k obtain n b where "at_sess (log s ! k) = Some (n, b)" "gone s n b"
    by blast
  with b show False unfolding gone_def by blast
qed

lemma inv_once_consume:
  assumes I: "inv_once s" and k: "k < length (log s)" "k \<notin> consumed s"
    and b: "\<And>n b. at_sess (log s ! k) = Some (n, b) \<Longrightarrow> boot s n = Some b"
    and ev: "pos_of ev = Some k"
    and s': "s' = s\<lparr>consumed := insert k (consumed s), alive := A, evs := evs s @ [(ev, t)]\<rparr>"
  shows "inv_once s'"
proof -
  note D = inv_onceD[OF I]
  have cnt: "length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) = 0" using fresh_pos[OF I k(2) b] .
  have ne: "\<And>n p b. ev \<noteq> Start n p b" "\<And>n p r. ev \<noteq> Deliver n p r" using ev by auto
  have ns: "\<And>p. \<not> is_start p ev" "\<And>r. \<not> is_del r ev" using ev by (cases ev; simp)+
  have g: "\<And>n b. gone s' n b = gone s n b" using s' by (simp add: gone_def)
  show ?thesis
  proof (rule inv_onceI)
    fix j assume "j \<in> consumed s'"
    then show "j < length (log s') \<and> (\<forall>n b. at_sess (log s' ! j) = Some (n, b) \<longrightarrow> b \<in> boots s')"
      using D(5) D(1) b k(1) s' by auto
  next
    fix ev' t' j assume a: "(ev', t') \<in> set (evs s')" "pos_of ev' = Some j"
    show "j < length (log s') \<and>
       (j \<in> consumed s' \<or> (\<exists>n b. at_sess (log s' ! j) = Some (n, b) \<and> gone s' n b))"
    proof (cases "(ev', t') \<in> set (evs s)")
      case True from D(6)[OF True a(2)] show ?thesis unfolding g using s' by auto
    next
      case False with a ev s' have "j = k" by auto then show ?thesis using k(1) s' by simp
    qed
  next
    fix n p c t' assume "(Start n p c, t') \<in> set (evs s')"
    then have "(Start n p c, t') \<in> set (evs s)" using s' ne(1)[of n p c] by auto
    from D(3)[OF this] show "started (st s') p = Some n \<and> began (st s') p = Some c \<and>
        ((n, p) \<in> acted s' \<or> gone s' n c)" unfolding g using s' by simp
  next
    fix n p r t' assume "(Deliver n p r, t') \<in> set (evs s')"
    then have "(Deliver n p r, t') \<in> set (evs s)" using s' ne(2)[of n p r] by auto
    from D(4)[OF this] show "\<exists>b. began (st s') p = Some b \<and> ((n, r) \<in> delivered s' \<or> gone s' n b)"
      unfolding g using s' by simp
  next
    fix j show "length (filter (\<lambda>x. pos_of (fst x) = Some j) (evs s')) \<le> 1"
      using D(9)[of j] cnt ev s' by (cases "j = k") auto
  qed (use D(1,2,7,8) ns s' in auto)
qed

lemma inv_once_step:
  assumes "s \<in> runs P" "keep_kind P" and se: "in_session P" shows "inv_once s"
  using assms(1)
proof (induction rule: runs.induct)
  case r0 then show ?case by (simp add: inv_once_def sys0_def)
next
  case (append s e S')
  note D = inv_onceD[OF append.IH]
  note R = inv_runsD[OF inv_runs_step[OF append.hyps(1)]]
  have st: "\<And>p n. started (st s) p = Some n \<Longrightarrow> started S' p = Some n" using started_step[OF append.hyps(2)] .
  have be: "\<And>p n b. started (st s) p = Some n \<Longrightarrow> began (st s) p = Some b \<Longrightarrow> began S' p = Some b"
    using began_step[OF append.hyps(2)] .
  have nth: "\<And>k. k < length (log s) \<Longrightarrow> (log s @ [e]) ! k = log s ! k" by (simp add: nth_append)
  let ?s = "s\<lparr>log := log s @ [e], st := S'\<rparr>"
  have g: "\<And>n b. gone ?s n b = gone s n b" by (simp add: gone_def)
  show ?case
  proof (rule inv_onceI)
    fix n p assume "(n, p) \<in> running ?s"
    then have a: "(n, p) \<in> running s" by simp
    from D(2)[OF a] be[OF R(2)[OF a]] show "\<exists>b. boot ?s n = Some b \<and> began (st ?s) p = Some b" by auto
  next
    fix n p b t assume "(Start n p b, t) \<in> set (evs ?s)"
    then have "(Start n p b, t) \<in> set (evs s)" by simp
    from D(3)[OF this] st be show "started (st ?s) p = Some n \<and> began (st ?s) p = Some b \<and>
       ((n, p) \<in> acted ?s \<or> gone ?s n b)" unfolding g by auto
  next
    fix n p r t assume "(Deliver n p r, t) \<in> set (evs ?s)"
    then have a: "(Deliver n p r, t) \<in> set (evs s)" by simp
    from D(4)[OF a] be R(5)[OF a]
    show "\<exists>b. began (st ?s) p = Some b \<and> ((n, r) \<in> delivered ?s \<or> gone ?s n b)" unfolding g by auto
  next
    fix k assume "k \<in> consumed ?s"
    then have "k \<in> consumed s" by simp
    from D(5)[OF this] nth show "k < length (log ?s) \<and>
       (\<forall>n b. at_sess (log ?s ! k) = Some (n, b) \<longrightarrow> b \<in> boots ?s)" by auto
  next
    fix ev t k assume "(ev, t) \<in> set (evs ?s)" and p: "pos_of ev = Some k"
    then have "(ev, t) \<in> set (evs s)" by simp
    from D(6)[OF this p] nth show "k < length (log ?s) \<and>
       (k \<in> consumed ?s \<or> (\<exists>n b. at_sess (log ?s ! k) = Some (n, b) \<and> gone ?s n b))" unfolding g by auto
  qed (use D(1,7,8,9) in auto)
next
  case (reboot s b n)
  note D = inv_onceD[OF reboot.IH]
  let ?s = "s\<lparr>running := {x \<in> running s. fst x \<noteq> n}, alive := {x \<in> alive s. fst x \<noteq> n},
      acted := {x \<in> acted s. fst x \<noteq> n}, delivered := {x \<in> delivered s. fst x \<noteq> n},
      consumed := {k \<in> consumed s. \<forall>b'. at_sess (log s ! k) \<noteq> Some (n, b')},
      boot := (boot s)(n \<mapsto> b), boots := insert b (boots s)\<rparr>"
  have old: "\<And>m c. gone s m c \<Longrightarrow> gone ?s m c" using reboot.hyps(2) by (auto simp: gone_def)
  have now: "\<And>c. c \<in> boots s \<Longrightarrow> gone ?s n c" using reboot.hyps(2) by (auto simp: gone_def)
  show ?case
  proof (rule inv_onceI)
    fix m c assume "boot ?s m = Some c" then show "c \<in> boots ?s" using D(1) by (auto split: if_splits)
  next
    fix m p assume "(m, p) \<in> running ?s"
    then show "\<exists>b. boot ?s m = Some b \<and> began (st ?s) p = Some b" using D(2) by auto
  next
    fix m p c t assume "(Start m p c, t) \<in> set (evs ?s)"
    then have a: "(Start m p c, t) \<in> set (evs s)" by simp
    show "started (st ?s) p = Some m \<and> began (st ?s) p = Some c \<and> ((m, p) \<in> acted ?s \<or> gone ?s m c)"
    proof (cases "gone s m c")
      case True with D(3)[OF a] old show ?thesis by auto
    next
      case False
      with D(3)[OF a] have x: "started (st s) p = Some m" "began (st s) p = Some c" "(m, p) \<in> acted s" by auto
      show ?thesis
      proof (cases "m = n")
        case False with x show ?thesis by simp
      next
        case True
        have "c \<in> boots s" using start_boot[OF reboot.hyps(1) a] .
        with now True x show ?thesis by simp
      qed
    qed
  next
    fix m p r t assume "(Deliver m p r, t) \<in> set (evs ?s)"
    then have a: "(Deliver m p r, t) \<in> set (evs s)" by simp
    from D(4)[OF a] obtain c where c: "began (st s) p = Some c" "(m, r) \<in> delivered s \<or> gone s m c" by blast
    have cb: "c \<in> boots s" using deliver_boot[OF reboot.hyps(1) se a c(1)] .
    show "\<exists>b. began (st ?s) p = Some b \<and> ((m, r) \<in> delivered ?s \<or> gone ?s m b)"
    proof (cases "m = n")
      case True with c(1) now[OF cb] show ?thesis by auto
    next
      case False with c old show ?thesis by auto
    qed
  next
    fix k assume "k \<in> consumed ?s"
    then show "k < length (log ?s) \<and> (\<forall>m b. at_sess (log ?s ! k) = Some (m, b) \<longrightarrow> b \<in> boots ?s)"
      using D(5) by auto
  next
    fix ev t k assume "(ev, t) \<in> set (evs ?s)" and p: "pos_of ev = Some k"
    then have "(ev, t) \<in> set (evs s)" by simp
    note d = D(6)[OF this p]
    show "k < length (log ?s) \<and>
       (k \<in> consumed ?s \<or> (\<exists>m c. at_sess (log ?s ! k) = Some (m, c) \<and> gone ?s m c))"
    proof (cases "k \<in> consumed ?s")
      case True with d show ?thesis by simp
    next
      case False
      show ?thesis
      proof (cases "k \<in> consumed s")
        case True
        with False obtain c where c: "at_sess (log s ! k) = Some (n, c)" by auto
        with D(5)[OF True] now[of c] d show ?thesis by auto
      next
        case False with d old show ?thesis by auto
      qed
    qed
  qed (use D(7,8,9) in auto)
next
  case (start s p n b)
  note D = inv_onceD[OF start.IH]
  have bp: "began (st s) p = Some b" using start.hyps(4) se by simp
  have none: "\<forall>x \<in> set (evs s). \<not> is_start p (fst x)"
  proof (rule ballI, rule notI)
    fix x assume x: "x \<in> set (evs s)" "is_start p (fst x)"
    then obtain n' b' where fx: "fst x = Start n' p b'" by (cases "fst x") auto
    with x(1) have "(Start n' p b', snd x) \<in> set (evs s)" by (metis prod.collapse)
    from D(3)[OF this] have y: "started (st s) p = Some n'" "began (st s) p = Some b'"
      "(n', p) \<in> acted s \<or> gone s n' b'" by auto
    with start.hyps(2,3,5) bp show False unfolding gone_def by auto
  qed
  have cnt: "length (filter (\<lambda>x. is_start p (fst x)) (evs s)) = 0" using filter_none[OF none] .
  let ?s = "s\<lparr>running := insert (n, p) (running s),
      alive := alive s \<union> {(n, p, m) | m. m \<in> dom (membs (st s) p)},
      acted := insert (n, p) (acted s),
      evs := evs s @ [(Start n p b, length (log s))]\<rparr>"
  have g: "\<And>n b. gone ?s n b = gone s n b" by (simp add: gone_def)
  show ?case
  proof (rule inv_onceI)
    fix q show "length (filter (\<lambda>x. is_start q (fst x)) (evs ?s)) \<le> 1"
      using D(7)[of q] cnt by (cases "q = p") auto
  next
    fix m q c t assume "(Start m q c, t) \<in> set (evs ?s)"
    then show "started (st ?s) q = Some m \<and> began (st ?s) q = Some c \<and> ((m, q) \<in> acted ?s \<or> gone ?s m c)"
      unfolding g using D(3) bp start.hyps(2) by auto
  next
    fix m q r t assume "(Deliver m q r, t) \<in> set (evs ?s)"
    then show "\<exists>b. began (st ?s) q = Some b \<and> ((m, r) \<in> delivered ?s \<or> gone ?s m b)"
      unfolding g using D(4) by auto
  next
    fix ev t k assume "(ev, t) \<in> set (evs ?s)" "pos_of ev = Some k"
    then show "k < length (log ?s) \<and>
       (k \<in> consumed ?s \<or> (\<exists>n b. at_sess (log ?s ! k) = Some (n, b) \<and> gone ?s n b))"
      unfolding g using D(6) by auto
  qed (use D(1,2,5,8,9) bp start.hyps(3) in auto)
next
  case (kill s n p)
  note D = inv_onceD[OF kill.IH]
  have g: "\<And>A R n b. gone (s\<lparr>running := R, alive := A\<rparr>) n b = gone s n b" by (simp add: gone_def)
  show ?case by (rule inv_onceI) (unfold g, use D in auto)
next
  case (guest_end s n g' m)
  note D = inv_onceD[OF guest_end.IH]
  have g: "\<And>A n b. gone (s\<lparr>alive := A\<rparr>) n b = gone s n b" by (simp add: gone_def)
  show ?case by (rule inv_onceI) (unfold g, use D in auto)
next
  case (add s k m g n b)
  show ?case
    by (rule inv_once_consume[OF add.IH add.hyps(2,5), where ev = "Add n g m k"
          and A = "insert (n, g, m) (alive s)" and t = "length (log s)"]) (use add.hyps(3,4) se in auto)
next
  case (deliver s n p r)
  note D = inv_onceD[OF deliver.IH]
  note R = inv_runsD[OF inv_runs_step[OF deliver.hyps(1)]]
  from D(2)[OF deliver.hyps(2)] obtain b where b: "boot s n = Some b" "began (st s) p = Some b" by blast
  have stp: "started (st s) p = Some n" using R(2) deliver.hyps(2) .
  have uniq: "\<And>p p'. (r, p) \<in> execs (st s) \<Longrightarrow> (r, p') \<in> execs (st s) \<Longrightarrow> p = p'"
    using inv_struct_logs[OF R(1) assms(2)] unfolding inv_struct_def by blast
  have none: "\<forall>x \<in> set (evs s). \<not> is_del r (fst x)"
  proof (rule ballI, rule notI)
    fix x assume x: "x \<in> set (evs s)" "is_del r (fst x)"
    then obtain n' p' where fx: "fst x = Deliver n' p' r" by (cases "fst x") auto
    with x(1) have y: "(Deliver n' p' r, snd x) \<in> set (evs s)" by (metis prod.collapse)
    from R(5)[OF y] uniq deliver.hyps(3) have pp: "p' = p" by blast
    with R(5)[OF y] stp have nn: "n' = n" by simp
    from D(4)[OF y] pp nn b deliver.hyps(4) show False unfolding gone_def by auto
  qed
  have cnt: "length (filter (\<lambda>x. is_del r (fst x)) (evs s)) = 0" using filter_none[OF none] .
  let ?s = "s\<lparr>delivered := insert (n, r) (delivered s),
      evs := evs s @ [(Deliver n p r, length (log s))]\<rparr>"
  have g: "\<And>n b. gone ?s n b = gone s n b" by (simp add: gone_def)
  show ?case
  proof (rule inv_onceI)
    fix q show "length (filter (\<lambda>x. is_del q (fst x)) (evs ?s)) \<le> 1"
      using D(8)[of q] cnt by (cases "q = r") auto
  next
    fix m q c t assume "(Start m q c, t) \<in> set (evs ?s)"
    then show "started (st ?s) q = Some m \<and> began (st ?s) q = Some c \<and> ((m, q) \<in> acted ?s \<or> gone ?s m c)"
      unfolding g using D(3) by auto
  next
    fix m q r' t assume a: "(Deliver m q r', t) \<in> set (evs ?s)"
    show "\<exists>b. began (st ?s) q = Some b \<and> ((m, r') \<in> delivered ?s \<or> gone ?s m b)"
    proof (cases "(Deliver m q r', t) \<in> set (evs s)")
      case True
      from D(4)[OF True] obtain c where "began (st s) q = Some c" "(m, r') \<in> delivered s \<or> gone s m c"
        by blast
      then show ?thesis unfolding g by auto
    next
      case False
      with a have "m = n" "q = p" "r' = r" by auto
      with b(2) show ?thesis by simp
    qed
  next
    fix ev t k assume "(ev, t) \<in> set (evs ?s)" "pos_of ev = Some k"
    then show "k < length (log ?s) \<and>
       (k \<in> consumed ?s \<or> (\<exists>n b. at_sess (log ?s ! k) = Some (n, b) \<and> gone ?s n b))"
      unfolding g using D(6) by auto
  qed (use D(1,2,5,7,9) in auto)
next
  case (connect s k p r n b)
  show ?case
    by (rule inv_once_consume[OF connect.IH connect.hyps(2,5), where ev = "Connect n p r k"
          and A = "alive s" and t = "length (log s)"]) (use connect.hyps(3,4) se in auto)
next
  case (admit s k n b)
  show ?case
    by (rule inv_once_consume[OF admit.IH admit.hyps(2,4), where ev = "Admit n b k"
          and A = "alive s" and t = "length (log s)"]) (use admit.hyps(3) in auto)
qed

section \<open>The statements, as SPEC section 7 words them\<close>

text \<open>O5: every start of a pod on a node follows an accepted Started entry, committed before
  it, which held only because the pod was desired in the state at that position. The entry is
  for the boot in which the pod is started (D17).\<close>
theorem O5:
  assumes "s \<in> runs P" "(Start n p b, t) \<in> set (evs s)"
  shows "\<exists>k < t. \<exists>bs. log s ! k = Started p n bs \<and> (in_session P \<longrightarrow> bs = b) \<and>
           (\<exists>Sk. (take k (log s), Sk) \<in> logs P \<and> desired P Sk n p)"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from D(4)[OF assms(2)] obtain k bs where
    k: "k < t" "log s ! k = Started p n bs" "in_session P \<longrightarrow> bs = b" by blast
  have "k < length (log s)" using k(1) D(3)[OF assms(2)] by simp
  from position[OF D(1) this] k(2) obtain Sk Sk' where
    "(take k (log s), Sk) \<in> logs P" "accept_entry P Sk (Started p n bs) = Some Sk'" by auto
  with started_frame k show ?thesis by blast
qed

text \<open>O5, last point: an instance is started at most once, on any node, also if nodes reboot and
  forget what they did (D17). So a pod or VM that was killed, or died in a reboot, comes back
  only as a new instance, with a new Started entry. Attacks.thy shows a second start without
  the rule in_session.\<close>
theorem start_once:
  assumes "s \<in> runs P" "keep_kind P" "in_session P"
  shows "length (filter (\<lambda>x. is_start p (fst x)) (evs s)) \<le> 1"
  using inv_onceD(7)[OF inv_once_step[OF assms]] .

text \<open>P6 and O6: every exec, log or debug request delivered into a pod is an accepted owner
  action naming that pod instance, committed before the delivery, signed with the key of
  the owner of the pod's source; and each request is delivered at most once, on any node.\<close>
theorem P6_O6:
  assumes "s \<in> runs P" "(Deliver n p r, t) \<in> set (evs s)"
  shows "\<exists>k < t. \<exists>a key Sk. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p \<and>
           (take k (log s), Sk) \<in> logs P \<and>
           (\<exists>src v sp x. inst Sk p = Some (src, v, sp) \<and> obj Sk src = Some x \<and> live x \<and>
              okey x = key)"
    and "keep_kind P \<Longrightarrow> in_session P \<Longrightarrow> length (filter (\<lambda>x. is_del r (fst x)) (evs s)) \<le> 1"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from D(5)[OF assms(2)] obtain k a key where
    k: "k < t" "log s ! k = Owner a key" "aid a = r" "aop a = Exec p" by blast
  have "k < length (log s)" using k(1) D(3)[OF assms(2)] by simp
  from position[OF D(1) this] k(2) obtain Sk Sk' where
    pk: "(take k (log s), Sk) \<in> logs P" "accept_entry P Sk (Owner a key) = Some Sk'" by auto
  then have "exec_step Sk a key p = Some Sk'" using k(4) by (simp add: owner_step_def split: if_splits)
  then have "\<exists>src v sp x. inst Sk p = Some (src, v, sp) \<and> obj Sk src = Some x \<and> live x \<and> okey x = key"
    by (auto simp: exec_step_def split: option.splits prod.splits if_splits)
  with k pk show "\<exists>k < t. \<exists>a key Sk. log s ! k = Owner a key \<and> aid a = r \<and> aop a = Exec p \<and>
           (take k (log s), Sk) \<in> logs P \<and>
           (\<exists>src v sp x. inst Sk p = Some (src, v, sp) \<and> obj Sk src = Some x \<and> live x \<and>
              okey x = key)" by blast
  show "keep_kind P \<Longrightarrow> in_session P \<Longrightarrow> length (filter (\<lambda>x. is_del r (fst x)) (evs s)) \<le> 1"
    using inv_onceD(8)[OF inv_once_step[OF assms(1)]] .
qed

text \<open>O9: every connection of a pod to a network or volume follows an accepted Connected entry,
  committed before it, at a position where the pod was joined: the resource was live, the pod
  declared it, and either the pod's owner owns the resource, or a live UseApproval for the
  pod's source was signed by the resource's owner. With D13, the pod was also still wanted on
  that node. With D15, the pod's spec names the owner that the resource has, and the approval
  names the owner that the pod has. Each entry is acted on at most once.\<close>
theorem O9:
  assumes "s \<in> runs P" "keep_kind P" "no_kc_admit P" "(Connect n p r k, t) \<in> set (evs s)"
  shows "k < t \<and> (\<exists>bs. log s ! k = Connected p r n bs) \<and>
    (\<exists>Sk src v sp x y q. (take k (log s), Sk) \<in> logs P \<and>
       (connect_wanted P \<longrightarrow> desired P Sk n p) \<and> inst Sk p = Some (src, v, sp) \<and>
       obj Sk src = Some x \<and> obj Sk r = Some y \<and> live y \<and> is_res (cont y) \<and>
       (r, q) \<in> uses sp \<and> (named_owner P \<longrightarrow> q = okey y) \<and>
       (okey x = okey y \<or>
        (\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r src q' \<and> okey z = okey y \<and>
           (named_owner P \<longrightarrow> q' = okey x))))"
    and "in_session P \<Longrightarrow> length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from D(6)[OF assms(4)] obtain bs where k: "k < t" "log s ! k = Connected p r n bs" by auto
  have "k < length (log s)" using k(1) D(3)[OF assms(4)] by simp
  from position[OF D(1) this] k(2) obtain Sk Sk' where
    pk: "(take k (log s), Sk) \<in> logs P" "accept_entry P Sk (Connected p r n bs) = Some Sk'" by auto
  then have j: "joined P Sk p r" and w: "connect_wanted P \<longrightarrow> desired P Sk n p"
    using connected_frame by blast+
  have own: "\<And>u z r' t' q'. obj Sk u = Some z \<Longrightarrow> cont z = CUse r' t' q' \<Longrightarrow>
      \<exists>y. obj Sk r' = Some y \<and> is_res (cont y) \<and> okey y = okey z"
    using inv_own_logs[OF pk(1) assms(2,3)] unfolding inv_own_def by blast
  from j obtain src v sp x y q where
    jj: "inst Sk p = Some (src, v, sp)" "obj Sk src = Some x" "obj Sk r = Some y" "live y"
        "is_res (cont y)" "(r, q) \<in> uses sp" "named_owner P \<longrightarrow> q = okey y"
        "okey x = okey y \<or> (\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r src q' \<and>
           (named_owner P \<longrightarrow> q' = okey x))"
    unfolding joined_def by blast
  from jj(8) have "okey x = okey y \<or>
      (\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r src q' \<and> okey z = okey y \<and>
         (named_owner P \<longrightarrow> q' = okey x))"
  proof
    assume "\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r src q' \<and> (named_owner P \<longrightarrow> q' = okey x)"
    then obtain u z q' where u: "obj Sk u = Some z" "live z" "cont z = CUse r src q'"
      "named_owner P \<longrightarrow> q' = okey x" by blast
    from own[OF u(1,3)] jj(3) have "okey z = okey y" by auto
    with u show ?thesis by blast
  qed simp
  with pk(1) jj(1-7) w k show "k < t \<and> (\<exists>bs. log s ! k = Connected p r n bs) \<and>
    (\<exists>Sk src v sp x y q. (take k (log s), Sk) \<in> logs P \<and>
       (connect_wanted P \<longrightarrow> desired P Sk n p) \<and> inst Sk p = Some (src, v, sp) \<and>
       obj Sk src = Some x \<and> obj Sk r = Some y \<and> live y \<and> is_res (cont y) \<and>
       (r, q) \<in> uses sp \<and> (named_owner P \<longrightarrow> q = okey y) \<and>
       (okey x = okey y \<or>
        (\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r src q' \<and> okey z = okey y \<and>
           (named_owner P \<longrightarrow> q' = okey x))))"
    by blast
  show "in_session P \<Longrightarrow> length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
    using inv_onceD(9)[OF inv_once_step[OF assms(1,2)]] .
qed

text \<open>O10 (with the conditional entry of D10): cluster keys are given to a boot b of machine n
  only after an accepted Admitted entry for n and b, committed before, at a position where n
  was a live NodeApproval, signed by the cluster owner.\<close>
theorem O10:
  assumes "s \<in> runs P" "keep_kind P" "no_kc_admit P" "(Admit n b k, t) \<in> set (evs s)"
  shows "k < t \<and> log s ! k = Admitted n b \<and>
    (\<exists>Sk h x. (take k (log s), Sk) \<in> logs P \<and> obj Sk n = Some x \<and> live x \<and>
       cont x = CNode h \<and> okey x = kc P)"
    and "in_session P \<Longrightarrow> length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from D(7)[OF assms(4)] have k: "k < t" "log s ! k = Admitted n b" by auto
  have "k < length (log s)" using k(1) D(3)[OF assms(4)] by simp
  from position[OF D(1) this] k(2) obtain Sk Sk' where
    pk: "(take k (log s), Sk) \<in> logs P" "accept_entry P Sk (Admitted n b) = Some Sk'" by auto
  then obtain h x where x: "obj Sk n = Some x" "live x" "cont x = CNode h"
    using admitted_frame unfolding node_ok_def by blast
  have "okey x = kc P" using inv_own_logs[OF pk(1) assms(2,3)] x unfolding inv_own_def by blast
  with k pk x show "k < t \<and> log s ! k = Admitted n b \<and>
    (\<exists>Sk h x. (take k (log s), Sk) \<in> logs P \<and> obj Sk n = Some x \<and> live x \<and>
       cont x = CNode h \<and> okey x = kc P)" by blast
  show "in_session P \<Longrightarrow> length (filter (\<lambda>x. pos_of (fst x) = Some k) (evs s)) \<le> 1"
    using inv_onceD(9)[OF inv_once_step[OF assms(1,2)]] .
qed

text \<open>Rule 8 for approvals: once the deletion of an approval is committed, it never again
  justifies a connection or an admission: at any later position it is not live.\<close>
theorem withdrawn_stays_withdrawn:
  assumes "(L, S) \<in> logs P" "j < k" "k \<le> length L"
    and "(take (Suc j) L, Sj) \<in> logs P" "obj Sj u = Some z" "\<not> live z"
    and "(take k L, Sk) \<in> logs P"
  shows "obj Sk u = Some z"
  using O1b[OF ordered[OF assms(4) assms(7)] assms(5,6)] assms(2) by simp

section \<open>O3 and O4: limits and capacity\<close>

definition on_node :: "state \<Rightarrow> node \<Rightarrow> iid set" where
  "on_node S n = {q. placed S q = Some n \<and> q \<notin> retired S}"

lemma load_on_node: "load S n = (\<Sum>q \<in> on_node S n. resq S q)"
  by (simp add: load_def on_node_def)

lemma finite_on_node: "inv_struct P S \<Longrightarrow> finite (on_node S n)"
proof -
  assume I: "inv_struct P S"
  then have "on_node S n \<subseteq> dom (inst S)" unfolding inv_struct_def on_node_def by blast
  moreover have "finite (dom (inst S))" using I unfolding inv_struct_def by blast
  ultimately show ?thesis by (rule finite_subset)
qed

lemma finite_active: "inv_struct P S \<Longrightarrow> finite (active S s v)"
proof -
  assume I: "inv_struct P S"
  have "active S s v \<subseteq> dom (inst S)" unfolding active_def by auto
  moreover have "finite (dom (inst S))" using I unfolding inv_struct_def by blast
  ultimately show ?thesis by (rule finite_subset)
qed

definition inv_cap :: "params \<Rightarrow> state \<Rightarrow> bool" where
  "inv_cap P S \<longleftrightarrow> (\<forall>n. load S n \<le> cap P n)"

definition inv_lim :: "state \<Rightarrow> bool" where
  "inv_lim S \<longleftrightarrow> (\<forall>s x. obj S s = Some x \<longrightarrow> card (active S s (ver x)) \<le> limit (cont x))"

lemma load_same: "placed S' = placed S \<Longrightarrow> retired S' = retired S \<Longrightarrow> inst S' = inst S \<Longrightarrow>
    load S' n = load S n"
  by (simp add: load_def resq_def)

lemma load_new:
  assumes I: "inv_struct P S" and n: "inst S p = None"
    and s: "inst S' = (inst S)(p \<mapsto> z)" "placed S' = placed S" "retired S' = retired S"
  shows "load S' n = load S n"
proof -
  have "p \<notin> on_node S n" using I n unfolding inv_struct_def on_node_def by auto
  then have rq: "\<And>q. q \<in> on_node S n \<Longrightarrow> resq S' q = resq S q" using s(1) by (auto simp: resq_def)
  have on: "on_node S' n = on_node S n" using s by (simp add: on_node_def)
  show ?thesis unfolding load_on_node on by (rule sum.cong[OF refl]) (rule rq)
qed

lemma inv_cap_step:
  assumes I: "inv_struct P S" and C: "inv_cap P S" and e: "accept_entry P S e = Some S'"
  shows "inv_cap P S'"
  unfolding inv_cap_def
proof
  fix n
  have C': "load S n \<le> cap P n" using C unfolding inv_cap_def by blast
  show "load S' n \<le> cap P n"
  proof (cases e)
    case (Owner a k)
    with owner_frame[OF e[unfolded Owner]] have "load S' n = load S n"
      by (intro load_same) (auto simp: same_rest_def)
    with C' show ?thesis by simp
  next
    case (Instance p s)
    with instance_frame[OF e[unfolded Instance]] obtain z where
      f: "inst S p = None" "S' = S\<lparr>inst := (inst S)(p \<mapsto> z)\<rparr>" by blast
    have "load S' n = load S n" by (rule load_new[OF I f(1)]) (simp_all add: f(2))
    with C' show ?thesis by simp
  next
    case (GroupInstance g s M)
    with group_frame[OF e[unfolded GroupInstance]] obtain z M' where
      f: "inst S g = None" "S' = S\<lparr>inst := (inst S)(g \<mapsto> z), membs := M'\<rparr>" by blast
    have "load S' n = load S n" by (rule load_new[OF I f(1)]) (simp_all add: f(2))
    with C' show ?thesis by simp
  next
    case (Member m g k bs)
    with member_frame[OF e[unfolded Member]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  next
    case (Place p m)
    with place_frame[OF e[unfolded Place]] obtain s v sp where
      f: "inst S p = Some (s, v, sp)" "p \<notin> retired S" "placed S p = None"
         "load S m + res sp \<le> cap P m" "S' = S\<lparr>placed := (placed S)(p \<mapsto> m)\<rparr>" by blast
    have rq: "resq S' = resq S" using f(5) by (simp add: resq_def fun_eq_iff)
    show ?thesis
    proof (cases "n = m")
      case True
      have "on_node S' n = insert p (on_node S n)" "p \<notin> on_node S n"
        using f True by (auto simp: on_node_def)
      then have "load S' n = resq S p + load S n"
        unfolding load_on_node rq using finite_on_node[OF I] by simp
      with f(1,4) True show ?thesis by (simp add: resq_def)
    next
      case False
      have "on_node S' n = on_node S n" using f False by (auto simp: on_node_def)
      then have "load S' n = load S n" unfolding load_on_node rq by simp
      with C' show ?thesis by simp
    qed
  next
    case (Retire p)
    with retire_frame[OF e[unfolded Retire]] have f: "S' = S\<lparr>retired := insert p (retired S)\<rparr>" by blast
    have rq: "resq S' = resq S" using f by (simp add: resq_def fun_eq_iff)
    have "on_node S' n \<subseteq> on_node S n" using f by (auto simp: on_node_def)
    then have "load S' n \<le> load S n" unfolding load_on_node rq
      using finite_on_node[OF I] by (simp add: sum_mono2)
    with C' show ?thesis by simp
  next
    case (Started p m bs)
    with started_frame[OF e[unfolded Started]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  next
    case (Connected p r m bs)
    with connected_frame[OF e[unfolded Connected]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  next
    case (Admitted h bs)
    with admitted_frame[OF e[unfolded Admitted]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  next
    case (Flushed v m bs f)
    with flushed_frame[OF e[unfolded Flushed]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  next
    case (Detached v m bs f)
    with detached_frame[OF e[unfolded Detached]] have "load S' n = load S n"
      by (intro load_same) auto
    with C' show ?thesis by simp
  qed
qed

lemma active_same: "inst S' = inst S \<Longrightarrow> retired S' = retired S \<Longrightarrow> active S' = active S"
  by (simp add: active_def fun_eq_iff)

lemma active_empty: "inv_struct P S \<Longrightarrow> obj S s = Some x \<Longrightarrow> ver x < v \<Longrightarrow> active S s v = {}"
  unfolding inv_struct_def active_def by fastforce

lemma lim_new:
  assumes I: "inv_struct P S" and Lm: "inv_lim S"
    and f: "inst S p = None" "obj S s0 = Some y" "card (active S s0 (ver y)) < limit (cont y)"
    and s: "inst S' = (inst S)(p \<mapsto> (s0, ver y, sp))" "retired S' = retired S" "obj S s = Some x"
  shows "card (active S' s (ver x)) \<le> limit (cont x)"
proof -
  have np: "p \<notin> active S s (ver x)" using f(1) by (simp add: active_def)
  have fin: "finite (active S s (ver x))" using finite_active[OF I] .
  show ?thesis
  proof (cases "s = s0 \<and> ver x = ver y")
    case True
    then have "active S' s (ver x) \<subseteq> insert p (active S s (ver x))"
      using s by (auto simp: active_def split: if_splits)
    then have "card (active S' s (ver x)) \<le> card (insert p (active S s (ver x)))"
      using fin by (simp add: card_mono)
    also have "\<dots> = Suc (card (active S s (ver x)))" using fin np by simp
    also have "\<dots> \<le> limit (cont x)" using f(2,3) s(3) True by simp
    finally show ?thesis .
  next
    case False
    then have "active S' s (ver x) \<subseteq> active S s (ver x)"
      using s by (auto simp: active_def split: if_splits)
    then have "card (active S' s (ver x)) \<le> card (active S s (ver x))" using fin by (simp add: card_mono)
    also have "\<dots> \<le> limit (cont x)" using Lm s(3) unfolding inv_lim_def by blast
    finally show ?thesis .
  qed
qed

lemma inv_lim_step:
  assumes I: "inv_struct P S" and Lm: "inv_lim S" and e: "accept_entry P S e = Some S'"
  shows "inv_lim S'"
  unfolding inv_lim_def
proof (intro allI impI)
  fix s x assume x': "obj S' s = Some x"
  have Lm': "\<And>s x. obj S s = Some x \<Longrightarrow> card (active S s (ver x)) \<le> limit (cont x)"
    using Lm unfolding inv_lim_def by blast
  show "card (active S' s (ver x)) \<le> limit (cont x)"
  proof (cases e)
    case (Owner a k)
    with owner_frame[OF e[unfolded Owner]] have act: "active S' = active S"
      by (intro active_same) (auto simp: same_rest_def)
    show ?thesis
    proof (cases "obj S s = Some x")
      case True with Lm' act show ?thesis by simp
    next
      case False
      text \<open>s was created or changed by this action: either it is new, or its version
        moved on, or only its live flag changed.\<close>
      show ?thesis
      proof (cases "obj S s")
        case None
        have "active S s (ver x) = {}" using I None unfolding inv_struct_def active_def by fastforce
        with act show ?thesis by simp
      next
        case (Some y)
        from obj_stays[OF e Some] x' have "ver y \<le> ver x" by auto
        show ?thesis
        proof (cases "ver y < ver x")
          case True with active_empty[OF I Some True] act show ?thesis by simp
        next
          case False
          with \<open>ver y \<le> ver x\<close> have vv: "ver x = ver y" by simp
          text \<open>Same version: only a delete, which keeps the content.\<close>
          have "cont x = cont y"
            using e Owner Some x' False vv
            by (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)
          with Lm'[OF Some] act vv show ?thesis by simp
        qed
      qed
    qed
  next
    case (Instance p s0)
    with instance_frame[OF e[unfolded Instance]] obtain y sp where
      f: "inst S p = None" "obj S s0 = Some y"
         "card (active S s0 (ver y)) < limit (cont y)"
         "S' = S\<lparr>inst := (inst S)(p \<mapsto> (s0, ver y, sp))\<rparr>" by blast
    show ?thesis by (rule lim_new[OF I Lm f(1-3)]) (use f(4) x' in simp_all)
  next
    case (GroupInstance g s0 M)
    with group_frame[OF e[unfolded GroupInstance]] obtain y sp M' where
      f: "inst S g = None" "obj S s0 = Some y"
         "card (active S s0 (ver y)) < limit (cont y)"
         "S' = S\<lparr>inst := (inst S)(g \<mapsto> (s0, ver y, sp)), membs := M'\<rparr>" by blast
    show ?thesis by (rule lim_new[OF I Lm f(1-3)]) (use f(4) x' in simp_all)
  next
    case (Member m g k bs)
    with member_frame[OF e[unfolded Member]] obtain z where "S' = S\<lparr>membs := z\<rparr>" by blast
    with x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Place p m)
    with place_frame[OF e[unfolded Place]] have "S' = S\<lparr>placed := (placed S)(p \<mapsto> m)\<rparr>" by blast
    with x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Retire p)
    with retire_frame[OF e[unfolded Retire]] have f: "S' = S\<lparr>retired := insert p (retired S)\<rparr>" by blast
    then have xo: "obj S s = Some x" using x' by simp
    have "active S' s (ver x) \<subseteq> active S s (ver x)" using f by (auto simp: active_def)
    then have "card (active S' s (ver x)) \<le> card (active S s (ver x))"
      using finite_active[OF I] by (simp add: card_mono)
    with Lm'[OF xo] show ?thesis by simp
  next
    case (Started p m bs)
    with started_frame[OF e[unfolded Started]] have
      "S' = S\<lparr>started := (started S)(p \<mapsto> m), began := (began S)(p \<mapsto> bs)\<rparr>" by blast
    with x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Connected p r m bs)
    with connected_frame[OF e[unfolded Connected]] obtain z h where "S' = S\<lparr>conn := z, holder := h\<rparr>" by blast
    with x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Admitted h bs)
    with admitted_frame[OF e[unfolded Admitted]] x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Flushed v m bs f)
    with flushed_frame[OF e[unfolded Flushed]] x' Lm' show ?thesis by (simp add: active_def)
  next
    case (Detached v m bs f)
    with detached_frame[OF e[unfolded Detached]] x' Lm' show ?thesis by (simp add: active_def)
  qed
qed

text \<open>O3 (safety) and O4, in every reachable state: the instances of each Pod or Deployment
  at its current version never exceed the number it declares (one for a PodGroup), and the pods placed on a node
  never need more than its capacity.\<close>
theorem O3_O4:
  assumes "(L, S) \<in> logs P" "keep_kind P"
  shows "obj S s = Some x \<Longrightarrow> card (active S s (ver x)) \<le> limit (cont x)"
    and "load S n \<le> cap P n"
proof -
  have "inv_struct P S \<and> inv_lim S \<and> inv_cap P S" using assms
  proof (induction rule: logs.induct)
    case nil
    have "inv_struct P init" by (rule inv_struct_init)
    moreover have "inv_lim init" "inv_cap P init"
      by (simp_all add: inv_lim_def inv_cap_def init_def load_def active_def)
    ultimately show ?case by blast
  next
    case (snoc L S e S')
    then show ?case using inv_struct_step inv_lim_step inv_cap_step by blast
  qed
  then show "obj S s = Some x \<Longrightarrow> card (active S s (ver x)) \<le> limit (cont x)"
    and "load S n \<le> cap P n" unfolding inv_lim_def inv_cap_def by blast+
qed

end
