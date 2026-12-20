(* What went wrong with the text of SPEC section 5 before decisions D10 and D13: concrete valid
   logs, checked by Isabelle, for the two rules that the proofs in Theorems.thy need and the
   text does not state:
   - keep_kind: an update keeps the object's kind;
   - no_kc_admit: the cluster owner's key is never admitted as an owner key;
   and for the rule that decision D13 added:
   - connect_wanted: a pod is connected only while it is still wanted on its node.
   Keys: 0 is the cluster owner, 1 is owner A, 2 is owner B. *)

theory Attacks
  imports PodGroups
begin

definition Plit :: params where
  "Plit = \<lparr>kc = 0, cap = (\<lambda>_. 10), hwk = (\<lambda>n. n), keep_kind = False, no_kc_admit = False,
           connect_wanted = False\<rparr>"

definition sp :: spec where "sp = \<lparr>res = 0, uses = {20}, ingroup = None\<rparr>"

definition act :: "op \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> aid \<Rightarrow> action" where
  "act x b v i = \<lparr>aop = x, aobj = b, aver = v, aid = i\<rparr>"

lemmas run_simps = Plit_def act_def sp_def step_defs create_ok_def admitted_def joined_def
  init_def active_def

text \<open>Attack 1: owner A turns one of its own pods into a UseApproval for B's network, by an
  update that changes the kind. B never signed anything about A's pod, yet A's pod is joined
  to B's network and the log accepts the Connected entry.\<close>
theorem kind_change_attack:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 1)) 10 0 1) 0]
          @ [Owner (act (Create 0 (COwner 2)) 11 0 2) 0]
          @ [Owner (act (Create 2 CNet) 20 0 3) 2]
          @ [Owner (act (Create 1 (CPod sp)) 30 0 4) 1]
          @ [Owner (act (Create 1 (CPod sp)) 31 0 5) 1]
          @ [Owner (act (Update (CUse 20 30)) 31 0 6) 1]
          @ [Instance 0 30]
          @ [Connected 0 20 0], S) \<in> logs Plit \<and>
       (\<nexists>u z. obj S u = Some z \<and> okey z = 2 \<and> cont z = CUse 20 30)"
  apply (rule exI)
  apply (rule conjI)
   apply (simp only: append_assoc[symmetric])
   apply (rule logs.snoc)+
           apply (rule logs.nil)
          apply (auto simp: run_simps split: if_split)
   apply (rule exI[of _ 31], simp)
  apply (auto split: if_splits)
  done

text \<open>Attack 2: the cluster owner admits its own key as an owner key, and then creates a pod
  of its own: the cluster owner's key now owns more than node approvals and admissions
  (O11c), and can run and enter pods.\<close>
theorem kc_admits_itself:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 0)) 10 0 1) 0]
          @ [Owner (act (Create 0 (CPod sp)) 30 0 2) 0], S) \<in> logs Plit \<and>
       (\<exists>x. obj S 30 = Some x \<and> okey x = 0 \<and> cont x = CPod sp)"
  apply (rule exI)
  apply (rule conjI)
   apply (simp only: append_assoc[symmetric])
   apply (rule logs.snoc)+
     apply (rule logs.nil)
    apply (auto simp: run_simps split: if_split)
  done

text \<open>Attack 3: owner A turns one of its pods into an OwnerAdmission for a new key 3, by an
  update that changes the kind. Key 3 was never admitted by the cluster owner, yet it can now
  create objects.\<close>
theorem self_made_admission:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 1)) 10 0 1) 0]
          @ [Owner (act (Create 1 (CPod sp)) 31 0 2) 1]
          @ [Owner (act (Update (COwner 3)) 31 0 3) 1]
          @ [Owner (act (Create 3 CNet) 40 0 4) 3], S) \<in> logs Plit \<and>
       (\<exists>x. obj S 40 = Some x \<and> okey x = 3) \<and>
       (\<forall>u z. obj S u = Some z \<longrightarrow> cont z = COwner 3 \<longrightarrow> okey z \<noteq> 0)"
  apply (rule exI)
  apply (rule conjI)
   apply (simp only: append_assoc[symmetric])
   apply (rule logs.snoc)+
       apply (rule logs.nil)
      apply (auto simp: run_simps split: if_split)
  apply (auto split: if_splits)
  done

text \<open>With the two rules (keep_kind and no_kc_admit), none of the three logs is valid any more:
  Theorems.O9 and Theorems.O11 hold for every valid log.\<close>

text \<open>Attack 4 (D13): with the rules of D10 but without connect_wanted, a pod is connected to a
  network after its own deletion was committed and its instance was retired.\<close>

definition Pd10 :: params where
  "Pd10 = Plit\<lparr>keep_kind := True, no_kc_admit := True\<rparr>"

definition Pnow :: params where "Pnow = Pd10\<lparr>connect_wanted := True\<rparr>"

theorem connect_after_own_deletion:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 1)) 10 0 1) 0]
          @ [Owner (act (Create 1 CNet) 20 0 2) 1]
          @ [Owner (act (Create 1 (CPod sp)) 30 0 3) 1]
          @ [Instance 0 30]
          @ [Owner (act Delete 30 0 4) 1]
          @ [Retire 0]
          @ [Connected 0 20 0], S) \<in> logs Pd10 \<and>
       (\<exists>x. obj S 30 = Some x \<and> \<not> live x) \<and> 0 \<in> retired S"
  apply (rule exI)
  apply (rule conjI)
   apply (simp only: append_assoc[symmetric])
   apply (rule logs.snoc)+
          apply (rule logs.nil)
         apply (auto simp: run_simps Pd10_def split: if_split)
  done

text \<open>With connect_wanted, Theorems.no_connect_after_change and Theorems.nothing_after_retire
  exclude this log. The rules are not too strict either: with all of them, a wanted pod on
  an approved node is started, connected, and connected again.\<close>
lemma pick_11 [simp]: "\<exists>u. u \<noteq> (10::nat) \<and> (u \<noteq> 10 \<longrightarrow> u = 11)"
  by (rule exI[of _ 11]) simp

theorem wanted_pod_connects:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 1)) 10 0 1) 0]
          @ [Owner (act (Create 0 (CNode 0)) 11 0 2) 0]
          @ [Owner (act (Create 1 CNet) 20 0 3) 1]
          @ [Owner (act (Create 1 (CPod sp)) 30 0 4) 1]
          @ [Instance 0 30]
          @ [Place 0 0]
          @ [Started 0 0]
          @ [Connected 0 20 0]
          @ [Connected 0 20 0], S) \<in> logs Pnow"
  apply (rule exI)
  apply (simp only: append_assoc[symmetric])
  apply (rule logs.snoc)+
           apply (rule logs.nil)
          apply (auto simp: run_simps Pd10_def Pnow_def node_ok_def load_def desired_def current_def split: if_split)
  done

text \<open>The rules for groups can be met as well: a group with one member is started and connected
  to a network of owner B, who approved the group; then a second pod joins the running VM.\<close>
definition gp :: spec where "gp = \<lparr>res = 0, uses = {}, ingroup = Some 40\<rparr>"

lemma pick_12 [simp]: "\<exists>u. u \<noteq> (10::nat) \<and> (u \<noteq> 10 \<longrightarrow> u \<noteq> 11 \<and> (u \<noteq> 11 \<longrightarrow> u = 12))"
  by (rule exI[of _ 12]) simp

lemma pick_50 [simp]:
  "\<exists>u. u \<noteq> (10::nat) \<and> (u \<noteq> 10 \<longrightarrow> u \<noteq> 11 \<and> (u \<noteq> 11 \<longrightarrow> u \<noteq> 12 \<and> (u \<noteq> 12 \<longrightarrow> u \<noteq> 20 \<and> (u \<noteq> 20 \<longrightarrow> u \<noteq> 40 \<and> (u \<noteq> 40 \<longrightarrow> u \<noteq> 30 \<and> (u \<noteq> 30 \<longrightarrow> u \<noteq> 31 \<and> (u \<noteq> 31 \<longrightarrow> u = 50)))))))"
  by (rule exI[of _ 50]) simp

theorem wanted_group_runs:
  "\<exists>S. ([] @ [Owner (act (Create 0 (COwner 1)) 10 0 1) 0]
          @ [Owner (act (Create 0 (CNode 0)) 11 0 2) 0]
          @ [Owner (act (Create 0 (COwner 2)) 12 0 3) 0]
          @ [Owner (act (Create 2 CNet) 20 0 4) 2]
          @ [Owner (act (Create 1 (CGroup sp 2)) 40 0 5) 1]
          @ [Owner (act (Create 1 (CPod gp)) 30 0 6) 1]
          @ [Owner (act (Create 1 (CPod gp)) 31 0 7) 1]
          @ [Owner (act (Create 2 (CUse 20 40)) 50 0 8) 2]
          @ [GroupInstance 0 40 [(30, 0)]]
          @ [Place 0 0]
          @ [Started 0 0]
          @ [Connected 0 20 0]
          @ [Member 31 0 0], S) \<in> logs Pnow \<and> membs S 0 30 = Some 0 \<and> membs S 0 31 = Some 0"
  apply (rule exI)
  apply (rule conjI)
   apply (simp only: append_assoc[symmetric])
   apply (rule logs.snoc)+
                apply (rule logs.nil)
               apply (auto simp: run_simps gp_def Pd10_def Pnow_def node_ok_def load_def desired_def
                 current_def names_def split: if_split)
  done

end
