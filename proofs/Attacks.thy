(* Why the rules are needed: concrete valid logs, checked by Isabelle, that do harm when a rule of
   the specification is left out. Attacks 1 to 4 are about the text before decisions D10 and D13,
   attacks 5 to 10 about the text before D15 to D19. The theorems named wanted_... and
   volume_moves show the opposite: with all rules, what should work does work.
   Keys: 0 is the cluster owner, 1 is owner A, 2 is owner B, 3 is owner C. *)

theory Attacks
  imports Sessions
begin

definition Plit :: params where
  "Plit = \<lparr>kc = 0, cap = (\<lambda>_. 10), keep_kind = False, no_kc_admit = False,
           connect_wanted = False, named_owner = False, approved_start = False,
           in_session = False, no_alone = False, one_holder = False\<rparr>"

definition sp :: spec where "sp = \<lparr>res = 0, uses = {(20, 1)}, ingroup = None\<rparr>"

definition act :: "op \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> aid \<Rightarrow> action" where
  "act x b v i = \<lparr>aop = x, aobj = b, aver = v, aid = i\<rparr>"

text \<open>The conditions of the model, in a form that the simplifier can compute on a given log.\<close>
definition some_obj :: "(oid \<Rightarrow> object option) \<Rightarrow> oid set \<Rightarrow> (object \<Rightarrow> bool) \<Rightarrow> bool" where
  "some_obj m A Q \<longleftrightarrow> (\<exists>u z. u \<notin> A \<and> m u = Some z \<and> Q z)"

lemma some_obj_upd: "some_obj (m(a \<mapsto> v)) A Q \<longleftrightarrow> a \<notin> A \<and> Q v \<or> some_obj m (insert a A) Q"
  unfolding some_obj_def by auto

lemma some_obj_empty: "\<not> some_obj Map.empty A Q" unfolding some_obj_def by simp

lemma admitted_c: "admitted S k = some_obj (obj S) {} (\<lambda>x. live x \<and> cont x = COwner k)"
  unfolding admitted_def some_obj_def by simp

lemma node_ok_c: "node_ok S n = (case obj S n of None \<Rightarrow> False | Some x \<Rightarrow> live x \<and> kind (cont x) = 5)"
proof -
  have "kind c = 5 \<longleftrightarrow> (\<exists>h. c = CNode h)" for c by (cases c) auto
  then show ?thesis unfolding node_ok_def by (auto split: option.splits)
qed

lemma is_vol_c: "is_vol S r = (case obj S r of None \<Rightarrow> False | Some y \<Rightarrow> kind (cont y) = 3)"
  unfolding is_vol_def by (auto split: option.splits)

lemma current_c: "current S m w = (case obj S m of None \<Rightarrow> False | Some y \<Rightarrow> live y \<and> ver y = w)"
  unfolding current_def by (auto split: option.splits)

lemma names_c: "names S m s = (case obj S m of None \<Rightarrow> False | Some y \<Rightarrow> group_of (cont y) = Some s)"
  unfolding names_def by (auto split: option.splits)

lemma desired_c: "desired P S n p = ((case inst S p of None \<Rightarrow> False | Some (s, v, c) \<Rightarrow>
    p \<notin> retired S \<and> placed S p = Some n \<and> current S s v) \<and> (approved_start P \<longrightarrow> node_ok S n) \<and>
    (\<forall>m w. membs S p m = Some w \<longrightarrow> current S m w))"
  unfolding desired_def current_def by (auto split: option.splits)

lemma joined_c: "joined P S p r = (case inst S p of None \<Rightarrow> False | Some (s, v, c) \<Rightarrow>
    (case obj S s of None \<Rightarrow> False | Some x \<Rightarrow> (case obj S r of None \<Rightarrow> False | Some y \<Rightarrow>
      live y \<and> is_res (cont y) \<and> (\<exists>k. (r, k) \<in> uses c \<and> (named_owner P \<longrightarrow> k = okey y)) \<and>
      (okey x = okey y \<or> some_obj (obj S) {} (\<lambda>z. live z \<and>
         (\<exists>k'. cont z = CUse r s k' \<and> (named_owner P \<longrightarrow> k' = okey x)))))))"
  unfolding joined_def some_obj_def by (auto split: option.splits; blast)

text \<open>No pod in these logs needs resources, so no node is ever full.\<close>
definition zero_res :: "(iid \<Rightarrow> (oid \<times> nat \<times> spec) option) \<Rightarrow> bool" where
  "zero_res m \<longleftrightarrow> (\<forall>q s v c. m q = Some (s, v, c) \<longrightarrow> res c = 0)"

lemma zero_res_upd: "res c = 0 \<Longrightarrow> zero_res m \<Longrightarrow> zero_res (m(p \<mapsto> (s, v, c)))"
  unfolding zero_res_def by auto

lemma zero_res_empty: "zero_res Map.empty" unfolding zero_res_def by simp

lemma load_c: "zero_res (inst S) \<Longrightarrow> load S n = 0"
  unfolding load_def resq_def zero_res_def by (rule sum.neutral) (auto split: option.splits)

definition act_of :: "(iid \<Rightarrow> (oid \<times> nat \<times> spec) option) \<Rightarrow> iid set \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> iid set" where
  "act_of m R s v = {p. \<exists>c. m p = Some (s, v, c) \<and> p \<notin> R}"

lemma active_c: "active S s v = act_of (inst S) (retired S) s v"
  unfolding active_def act_of_def by simp

lemma act_of_upd: "act_of (m(p \<mapsto> (s', v', c))) R s v =
    (if s' = s \<and> v' = v \<and> p \<notin> R then insert p (act_of m R s v) else act_of m R s v - {p})"
  unfolding act_of_def by auto

lemma act_of_empty: "act_of Map.empty R s v = {}" unfolding act_of_def by simp

text \<open>Only instances in R are connected to v: the condition for Detached.\<close>
definition only_in :: "(iid \<Rightarrow> oid set) \<Rightarrow> oid \<Rightarrow> iid set \<Rightarrow> bool" where
  "only_in f v R \<longleftrightarrow> (\<forall>p. v \<in> f p \<longrightarrow> p \<in> R)"

lemma only_in_upd: "only_in (f(a := A)) v R \<longleftrightarrow> (v \<in> A \<longrightarrow> a \<in> R) \<and> only_in f v (insert a R)"
  unfolding only_in_def by auto

lemma only_in_empty: "only_in (\<lambda>_. {}) v R" unfolding only_in_def by simp

lemma detached_c: "accept_entry P S (Detached v n b stale) = (if holder S v = Some (n, b) \<and>
        only_in (conn S) v (retired S) \<and> stale = (\<not> (node_ok S n \<and> cur S n = Some b))
      then Some (S\<lparr>holder := (holder S)(v := None)\<rparr>) else None)"
  unfolding only_in_def by simp

declare accept_entry.simps(11) [simp del]

text \<open>A log is valid if every entry is accepted, one after the other.\<close>
fun play :: "params \<Rightarrow> state \<Rightarrow> entry list \<Rightarrow> state option" where
  "play P S [] = Some S"
| "play P S (e # L) = (case accept_entry P S e of None \<Rightarrow> None | Some S' \<Rightarrow> play P S' L)"

lemma play_logs: "play P S L = Some S' \<Longrightarrow> (L0, S) \<in> logs P \<Longrightarrow> (L0 @ L, S') \<in> logs P"
proof (induction L arbitrary: L0 S)
  case Nil then show ?case by simp
next
  case (Cons e L)
  then obtain S1 where 1: "accept_entry P S e = Some S1" "play P S1 L = Some S'"
    by (auto split: option.splits)
  from Cons.IH[OF 1(2) logs.snoc[OF Cons.prems(2) 1(1)]] show ?case by simp
qed

lemma valid_log:
  assumes "case play P init L of None \<Rightarrow> False | Some S \<Rightarrow> Q S"
  shows "\<exists>S. (L, S) \<in> logs P \<and> Q S"
proof -
  from assms obtain S where "play P init L = Some S" "Q S" by (auto split: option.splits)
  with play_logs[OF this(1) logs.nil] show ?thesis by auto
qed

definition Pd10 :: params where
  "Pd10 = Plit\<lparr>keep_kind := True, no_kc_admit := True\<rparr>"

text \<open>The rules after D10, D13 and D14, but before D15 to D19.\<close>
definition Pd14 :: params where "Pd14 = Pd10\<lparr>connect_wanted := True\<rparr>"

text \<open>All rules, D10 to D19.\<close>
definition Pnow :: params where
  "Pnow = Pd10\<lparr>connect_wanted := True, named_owner := True, approved_start := True,
               in_session := True, no_alone := True, one_holder := True\<rparr>"

definition us :: "(oid \<times> key) set \<Rightarrow> oid option \<Rightarrow> spec" where
  "us u g = \<lparr>res = 0, uses = u, ingroup = g\<rparr>"

lemmas log_simps = Plit_def Pd10_def Pd14_def Pnow_def act_def sp_def us_def step_defs create_ok_def
  admitted_c joined_c desired_c current_c names_c node_ok_c is_vol_c here_def init_def
  active_c act_of_upd act_of_empty load_c zero_res_upd zero_res_empty some_obj_upd some_obj_empty
  detached_c only_in_upd only_in_empty

text \<open>Attack 1: owner A turns one of its own pods into a UseApproval for B's network, by an
  update that changes the kind. B never signed anything about A's pod, yet A's pod is joined
  to B's network and the log accepts the Connected entry.\<close>
theorem kind_change_attack:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (COwner 2)) 11 0 2) 0,
           Owner (act (Create 2 CNet) 20 0 3) 2,
           Owner (act (Create 1 (CPod sp)) 30 0 4) 1,
           Owner (act (Create 1 (CPod sp)) 31 0 5) 1,
           Owner (act (Update (CUse 20 30 1)) 31 0 6) 1,
           Instance 0 30,
           Connected 0 20 0 0], S) \<in> logs Plit \<and>
       (\<nexists>u z. obj S u = Some z \<and> okey z = 2 \<and> cont z = CUse 20 30 1)"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 2: the cluster owner admits its own key as an owner key, and then creates a pod
  of its own: the cluster owner's key now owns more than node approvals and admissions
  (O11c), and can run and enter pods.\<close>
theorem kc_admits_itself:
  "\<exists>S. ([Owner (act (Create 0 (COwner 0)) 10 0 1) 0,
           Owner (act (Create 0 (CPod sp)) 30 0 2) 0], S) \<in> logs Plit \<and>
       (\<exists>x. obj S 30 = Some x \<and> okey x = 0 \<and> cont x = CPod sp)"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 3: owner A turns one of its pods into an OwnerAdmission for a new key 3, by an
  update that changes the kind. Key 3 was never admitted by the cluster owner, yet it can now
  create objects.\<close>
theorem self_made_admission:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 1 (CPod sp)) 31 0 2) 1,
           Owner (act (Update (COwner 3)) 31 0 3) 1,
           Owner (act (Create 3 CNet) 40 0 4) 3], S) \<in> logs Plit \<and>
       (\<exists>x. obj S 40 = Some x \<and> okey x = 3) \<and>
       (\<forall>u z. obj S u = Some z \<longrightarrow> cont z = COwner 3 \<longrightarrow> okey z \<noteq> 0)"
  by (rule valid_log) (simp add: log_simps)

text \<open>With the two rules (keep_kind and no_kc_admit), none of the three logs is valid any more:
  Theorems.O9 and Theorems.O11 hold for every valid log.\<close>

text \<open>Attack 4 (D13): with the rules of D10 but without connect_wanted, a pod is connected to a
  network after its own deletion was committed and its instance was retired.\<close>

theorem connect_after_own_deletion:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 1 CNet) 20 0 2) 1,
           Owner (act (Create 1 (CPod sp)) 30 0 3) 1,
           Instance 0 30,
           Owner (act Delete 30 0 4) 1,
           Retire 0,
           Connected 0 20 0 0], S) \<in> logs Pd10 \<and>
       (\<exists>x. obj S 30 = Some x \<and> \<not> live x) \<and> 0 \<in> retired S"
  by (rule valid_log) (simp add: log_simps)

text \<open>With connect_wanted, Theorems.no_connect_after_change and Theorems.nothing_after_retire
  exclude this log. The rules are not too strict either: with all of them, a wanted pod on
  an approved node is started, connected, and connected again.\<close>
theorem wanted_pod_connects:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 1 CNet) 20 0 3) 1,
           Owner (act (Create 1 (CPod sp)) 30 0 4) 1,
           Instance 0 30,
           Admitted 11 0,
           Place 0 11,
           Started 0 11 0,
           Connected 0 20 11 0,
           Connected 0 20 11 0], S) \<in> logs Pnow \<and> 20 \<in> conn S 0"
  by (rule valid_log) (simp add: log_simps)

text \<open>The rules for groups can be met as well: a group with one member is started and connected
  to a network of owner B, who approved the group; then a second pod joins the running VM.\<close>
theorem wanted_group_runs:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 0 (COwner 2)) 12 0 3) 0,
           Owner (act (Create 2 CNet) 20 0 4) 2,
           Owner (act (Create 1 (CGroup (us {(20, 2)} None) 2)) 40 0 5) 1,
           Owner (act (Create 1 (CPod (us {} (Some 40)))) 30 0 6) 1,
           Owner (act (Create 1 (CPod (us {} (Some 40)))) 31 0 7) 1,
           Owner (act (Create 2 (CUse 20 40 1)) 50 0 8) 2,
           GroupInstance 0 40 [(30, 0)],
           Admitted 11 0,
           Place 0 11,
           Started 0 11 0,
           Connected 0 20 11 0,
           Member 31 0 11 0], S) \<in> logs Pnow \<and> membs S 0 30 = Some 0 \<and> membs S 0 31 = Some 0"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 5 (D15): B approves pod 30 of A for its network, before A has created that pod.
  C (key 3) sees the ID, creates object 30 first, and is connected to B's network.\<close>
theorem approval_taken_by_another:
  "\<exists>S. ([Owner (act (Create 0 (COwner 2)) 10 0 1) 0,
           Owner (act (Create 0 (COwner 3)) 11 0 2) 0,
           Owner (act (Create 0 (CNode 0)) 12 0 3) 0,
           Owner (act (Create 2 CNet) 20 0 4) 2,
           Owner (act (Create 2 (CUse 20 30 1)) 50 0 5) 2,
           Owner (act (Create 3 (CPod (us {(20, 2)} None))) 30 0 6) 3,
           Instance 0 30,
           Place 0 12,
           Started 0 12 0,
           Connected 0 20 12 0], S) \<in> logs Pd14 \<and>
       20 \<in> conn S 0 \<and> (\<exists>x. obj S 30 = Some x \<and> okey x = 3) \<and>
       (\<forall>u z k. obj S u = Some z \<longrightarrow> cont z = CUse 20 30 k \<longrightarrow> k = 1)"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 6 (D15): A's pod asks for network 20 of B, which does not exist yet. C creates
  object 20 first, approves A's pod, and receives A's traffic.\<close>
theorem network_offered_by_another:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (COwner 3)) 11 0 2) 0,
           Owner (act (Create 0 (CNode 0)) 12 0 3) 0,
           Owner (act (Create 1 (CPod (us {(20, 2)} None))) 30 0 4) 1,
           Owner (act (Create 3 CNet) 20 0 5) 3,
           Owner (act (Create 3 (CUse 20 30 1)) 50 0 6) 3,
           Instance 0 30,
           Place 0 12,
           Started 0 12 0,
           Connected 0 20 12 0], S) \<in> logs Pd14 \<and>
       20 \<in> conn S 0 \<and> (\<exists>y. obj S 20 = Some y \<and> okey y = 3)"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 7 (D16): a pod placed on a machine is started there after the cluster owner
  withdrew the machine's approval.\<close>
theorem start_on_withdrawn_machine:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 1 (CPod (us {} None))) 30 0 3) 1,
           Instance 0 30,
           Place 0 11,
           Owner (act Delete 11 0 4) 0,
           Started 0 11 0], S) \<in> logs Pd14 \<and>
       started S 0 = Some 11 \<and> \<not> node_ok S 11"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 8 (D17): without in_session, an agent that lost its memory in a reboot starts an
  instance a second time from its old Started entry. This works for every started instance.\<close>
lemma idle_run:
  "(L, S) \<in> logs P \<Longrightarrow> sys0\<lparr>log := L, st := S\<rparr> \<in> runs P"
proof (induction rule: logs.induct)
  case nil then show ?case using runs.r0 by (simp add: sys0_def)
next
  case (snoc L S e S')
  from runs.append[OF snoc.IH, of e S'] snoc.hyps(2) show ?case by simp
qed

theorem second_start_after_reboot:
  assumes "(L, S) \<in> logs P" "started S p = Some n" "\<not> in_session P"
  shows "\<exists>s \<in> runs P. log s = L \<and> length (filter (\<lambda>x. is_start p (fst x)) (evs s)) = 2"
proof -
  let ?s0 = "sys0\<lparr>log := L, st := S\<rparr>"
  note r0 = idle_run[OF assms(1)]
  note r1 = runs.reboot[OF r0, of 0 n]
  note r2 = runs.start[OF r1[simplified], of p n 0]
  note r3 = runs.reboot[OF r2, of 1 n]
  note r4 = runs.start[OF r3, of p n 1]
  show ?thesis by (rule bexI[OF _ r4]) (use assms(2,3) in \<open>simp_all add: sys0_def\<close>)
qed

text \<open>Attack 9 (D18): a pod that names a group runs alone and in the group's VM at the same
  time.\<close>
theorem group_pod_twice:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 1 (CGroup (us {} None) 2)) 40 0 3) 1,
           Owner (act (Create 1 (CPod (us {} (Some 40)))) 31 0 4) 1,
           Instance 0 31,
           GroupInstance 1 40 [(31, 0)],
           Place 0 11,
           Place 1 11,
           Started 0 11 0,
           Started 1 11 0], S) \<in> logs Pd14 \<and>
       started S 0 = Some 11 \<and> (\<exists>sp. inst S 0 = Some (31, 0, sp)) \<and>
       started S 1 = Some 11 \<and> membs S 1 31 = Some 0"
  by (rule valid_log) (simp add: log_simps)

text \<open>Attack 10 (D19): two replicas on two machines are connected to one volume.\<close>
theorem volume_on_two_machines:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 0 (CNode 1)) 12 0 3) 0,
           Owner (act (Create 1 CVol) 21 0 4) 1,
           Owner (act (Create 1 (CDeploy (us {(21, 1)} None) 2)) 30 0 5) 1,
           Instance 0 30,
           Instance 1 30,
           Place 0 11,
           Place 1 12,
           Started 0 11 0,
           Started 1 12 1,
           Connected 0 21 11 0,
           Connected 1 21 12 1], S) \<in> logs Pd14 \<and>
       21 \<in> conn S 0 \<and> 21 \<in> conn S 1 \<and> started S 0 = Some 11 \<and> started S 1 = Some 12 \<and>
       retired S = {}"
  by (rule valid_log) (simp add: log_simps)

text \<open>With all rules, a volume still moves: node 11 holds it, records its state and reboots; the
  instance that died is retired, the stale holder is removed, and a second replica on node 12
  is connected.\<close>
theorem volume_moves:
  "\<exists>S. ([Owner (act (Create 0 (COwner 1)) 10 0 1) 0,
           Owner (act (Create 0 (CNode 0)) 11 0 2) 0,
           Owner (act (Create 0 (CNode 1)) 12 0 3) 0,
           Owner (act (Create 1 CVol) 21 0 4) 1,
           Owner (act (Create 1 (CDeploy (us {(21, 1)} None) 2)) 30 0 5) 1,
           Admitted 11 0,
           Admitted 12 1,
           Instance 0 30,
           Instance 1 30,
           Place 0 11,
           Place 1 12,
           Started 0 11 0,
           Started 1 12 1,
           Connected 0 21 11 0,
           Flushed 21 11 0 7,
           Admitted 11 2,
           Retire 0,
           Detached 21 11 0 True,
           Connected 1 21 12 1], S) \<in> logs Pnow \<and>
       holder S 21 = Some (12, 1) \<and> fprint S 21 = Some 7"
  by (rule valid_log) (simp add: log_simps)

end
