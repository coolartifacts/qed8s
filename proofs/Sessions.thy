(* Withdrawn machines, reboots, pods of a group, and volumes: what decisions D16 to D19 give, for
   logs of any length. D15 is part of O9 (Theorems.thy) and O13c (PodGroups.thy); that nothing
   starts twice across reboots (D17) is Theorems.start_once. *)

theory Sessions
  imports PodGroups
begin

section \<open>A withdrawn machine gets nothing new (D16)\<close>

text \<open>The entries that give node n something: a pod, a start, a member, a connection, a
  session with the cluster's keys, or a new state of a volume.\<close>
definition gives :: "entry \<Rightarrow> node \<Rightarrow> bool" where
  "gives e n \<longleftrightarrow> (\<exists>p. e = Place p n) \<or> (\<exists>p b. e = Started p n b) \<or> (\<exists>m g b. e = Member m g n b) \<or>
     (\<exists>p r b. e = Connected p r n b) \<or> (\<exists>b. e = Admitted n b) \<or> (\<exists>v b f. e = Flushed v n b f)"

lemma gives_approved:
  assumes e: "accept_entry P S e = Some S'" and g: "gives e n"
    and P: "approved_start P" "connect_wanted P" "one_holder P"
  shows "node_ok S n"
  using g unfolding gives_def
proof (elim disjE exE)
  fix p assume "e = Place p n" with place_frame e show ?thesis by blast
next
  fix p b assume "e = Started p n b"
  with started_frame e have "desired P S n p" by blast
  with P(1) show ?thesis unfolding desired_def by blast
next
  fix m g b assume "e = Member m g n b"
  with member_frame e have "desired P S n g" by blast
  with P(1) show ?thesis unfolding desired_def by blast
next
  fix p r b assume "e = Connected p r n b"
  with connected_frame e P(2) have "desired P S n p" by blast
  with P(1) show ?thesis unfolding desired_def by blast
next
  fix b assume "e = Admitted n b" with admitted_frame e show ?thesis by blast
next
  fix v b f assume "e = Flushed v n b f" with flushed_frame e P(3) show ?thesis by blast
qed

text \<open>Once the cluster owner's deletion of a NodeApproval is committed, that node is given
  nothing any more, not even a start of a pod that was placed there before.\<close>
theorem nothing_on_withdrawn_node:
  assumes L: "(L, S) \<in> logs P"
    and P: "approved_start P" "connect_wanted P" "one_holder P"
    and j: "j < length L" "L ! j = Owner a key" "aobj a = n" "aop a = Delete"
    and k: "k < length L" "gives (L ! k) n"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(2) k(2) unfolding gives_def by auto
  ultimately have kj: "j < k" by simp
  from position[OF L j(1)] j(2) obtain Sj Sj' where
    pj: "accept_entry P Sj (Owner a key) = Some Sj'" "(take (Suc j) L, Sj') \<in> logs P" by auto
  from pj(1) j(3,4) obtain x where x: "obj Sj' n = Some x" "\<not> live x"
    by (auto simp: step_defs split: option.splits if_splits)
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  have "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(2) pk(1)] kj by simp
  from O1b[OF this x] have "\<not> node_ok Sk n" using x(2) unfolding node_ok_def by auto
  with gives_approved[OF pk(2) k(2) P] show False by blast
qed

section \<open>Nothing from an earlier boot (D17)\<close>

lemma cur_frame:
  assumes e: "accept_entry P S e = Some S'"
  shows "(cur S' = cur S \<and> sused S' = sused S) \<or>
    (\<exists>n b. e = Admitted n b \<and> b \<notin> sused S \<and> cur S' = (cur S)(n \<mapsto> b) \<and> sused S' = insert b (sused S))"
proof (cases e)
  case (Owner a k) with owner_frame[OF e[unfolded Owner]] show ?thesis by (simp add: same_rest_def)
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

lemma later_sused: "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> b \<in> sused S \<Longrightarrow> b \<in> sused S'"
proof (induction rule: rtranclp_induct)
  case (step S1 S2)
  from step.hyps(2) obtain e where "accept_entry P S1 e = Some S2" by (auto simp: Theorems.step_def)
  from cur_frame[OF this] step.IH[OF step.prems] show ?case by auto
qed

lemma session_over:
  "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> b \<in> sused S \<Longrightarrow> cur S n \<noteq> Some b \<Longrightarrow> b \<in> sused S' \<and> cur S' n \<noteq> Some b"
proof (induction rule: rtranclp_induct)
  case (step S1 S2)
  from step.hyps(2) obtain e where "accept_entry P S1 e = Some S2" by (auto simp: Theorems.step_def)
  from cur_frame[OF this] step.IH[OF step.prems] show ?case by (auto split: if_splits)
qed simp

text \<open>The entries that name the boot session of a node, and count only during it.\<close>
definition of_boot :: "entry \<Rightarrow> node \<Rightarrow> sess \<Rightarrow> bool" where
  "of_boot e n b \<longleftrightarrow> (\<exists>p. e = Started p n b) \<or> (\<exists>m g. e = Member m g n b) \<or>
     (\<exists>p r. e = Connected p r n b) \<or> (\<exists>v f. e = Flushed v n b f)"

lemma of_boot_current:
  assumes e: "accept_entry P S e = Some S'" and o: "of_boot e n b" and P: "in_session P" "one_holder P"
  shows "cur S n = Some b"
  using o unfolding of_boot_def
proof (elim disjE exE)
  fix p assume "e = Started p n b" with started_frame e P(1) show ?thesis by blast
next
  fix m g assume "e = Member m g n b"
  with member_frame e have "here P S n b g" by blast with P(1) show ?thesis unfolding here_def by blast
next
  fix p r assume "e = Connected p r n b"
  with connected_frame e have "here P S n b p" by blast with P(1) show ?thesis unfolding here_def by blast
next
  fix v f assume "e = Flushed v n b f" with flushed_frame e P(2) show ?thesis by blast
qed

text \<open>Once a node is admitted again after a reboot (session c), no entry of its earlier session b
  is accepted any more: no start, member, connection or flush.\<close>
theorem nothing_from_old_session:
  assumes L: "(L, S) \<in> logs P" and P: "in_session P" "one_holder P"
    and i: "i < j" "L ! i = Admitted n b" and j: "j < length L" "L ! j = Admitted n c"
    and k: "k < length L" "of_boot (L ! k) n b"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(2) k(2) unfolding of_boot_def by auto
  ultimately have kj: "j < k" by simp
  have il: "i < length L" using i(1) j(1) by simp
  from position[OF L il] i(2) obtain Si Si' where
    pi: "accept_entry P Si (Admitted n b) = Some Si'" "(take (Suc i) L, Si') \<in> logs P" by auto
  from position[OF L j(1)] j(2) obtain Sj Sj' where
    pj: "(take j L, Sj) \<in> logs P" "accept_entry P Sj (Admitted n c) = Some Sj'"
        "(take (Suc j) L, Sj') \<in> logs P" by auto
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  have "b \<in> sused Si'" using admitted_frame[OF pi(1)] by simp
  moreover have "(step P)\<^sup>*\<^sup>* Si' Sj" using ordered[OF pi(2) pj(1)] i(1) by simp
  ultimately have b: "b \<in> sused Sj" using later_sused by blast
  with admitted_frame[OF pj(2)] have "b \<in> sused Sj'" "cur Sj' n \<noteq> Some b" by auto
  moreover have "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(3) pk(1)] kj by simp
  ultimately have "cur Sk n \<noteq> Some b" using session_over by blast
  with of_boot_current[OF pk(2) k(2) P] show False by blast
qed

section \<open>A pod of a group runs only in the group's VM (D18)\<close>

lemma group_no_group: "is_group c \<Longrightarrow> group_of c = None" by (cases c) auto

text \<open>The source of an instance never names a group. So a pod that names one is only ever a
  member of an instance, and with one_group_instance it runs at most once.\<close>
theorem group_pod_never_alone:
  assumes "(L, S) \<in> logs P" "keep_kind P" "no_alone P"
  shows "inst S p = Some (s, v, sp) \<Longrightarrow> obj S s = Some x \<Longrightarrow> group_of (cont x) = None"
  using assms
proof (induction arbitrary: p s v sp x rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  note e = snoc.hyps(2)
  have old_ok: "group_of (cont x) = None" if y: "obj S s = Some y" "group_of (cont y) = None" for y
    using group_stays[OF e y(1)] snoc.prems(2) y(2) by auto
  show ?case
  proof (cases "inst S p")
    case (Some z)
    with inst_stays[OF e Some] snoc.prems(1) have i: "inst S p = Some (s, v, sp)" by simp
    with inv_struct_logs[OF snoc.hyps(1) snoc.prems(3)] obtain y where y: "obj S s = Some y"
      unfolding inv_struct_def by blast
    from snoc.IH[OF i y snoc.prems(3,4)] old_ok[OF y] show ?thesis by blast
  next
    case None
    show ?thesis
    proof (cases "(\<exists>q t. e = Instance q t) \<or> (\<exists>g t M. e = GroupInstance g t M)")
      case True
      then show ?thesis
      proof (elim disjE exE)
        fix q t assume E: "e = Instance q t"
        from instance_frame[OF e[unfolded E]] snoc.prems(1,4) None old_ok show ?thesis
          by (auto split: if_splits)
      next
        fix g t M assume E: "e = GroupInstance g t M"
        from group_frame[OF e[unfolded E]] snoc.prems(1) None old_ok group_no_group show ?thesis
          by (auto split: if_splits)
      qed
    next
      case False
      have "inst S' = inst S"
      proof (cases e)
        case (Owner a k) with owner_frame[OF e[unfolded Owner]] show ?thesis by (simp add: same_rest_def)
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
        case (Flushed w n bs f) with flushed_frame[OF e[unfolded Flushed]] show ?thesis by auto
      next
        case (Detached w n bs f) with detached_frame[OF e[unfolded Detached]] show ?thesis by auto
      qed (use False in auto)
      with None snoc.prems(1) show ?thesis by simp
    qed
  qed
qed

section \<open>A volume is on one machine (D19, P5f)\<close>

lemma holder_frame:
  assumes e: "accept_entry P S e = Some S'"
  shows "holder S' = holder S \<or>
    (\<exists>p r n b. e = Connected p r n b \<and> is_vol S r \<and> holder S' = (holder S)(r \<mapsto> (n, b))) \<or>
    (\<exists>v n b z. e = Detached v n b z \<and> holder S' = (holder S)(v := None))"
proof (cases e)
  case (Owner a k) with owner_frame[OF e[unfolded Owner]] show ?thesis by (simp add: same_rest_def)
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

definition inv_vol :: "state \<Rightarrow> bool" where
  "inv_vol S \<longleftrightarrow> (\<forall>p r. r \<in> conn S p \<longrightarrow> obj S r \<noteq> None \<and>
     (p \<notin> retired S \<longrightarrow> is_vol S r \<longrightarrow>
        (\<exists>n b. holder S r = Some (n, b) \<and> started S p = Some n \<and> began S p = Some b)))"

lemma inv_vol_step:
  assumes I: "inv_vol S" and e: "accept_entry P S e = Some S'"
    and P: "keep_kind P" "in_session P" "one_holder P"
  shows "inv_vol S'"
  unfolding inv_vol_def
proof (intro allI impI)
  fix p r assume r: "r \<in> conn S' p"
  show "obj S' r \<noteq> None \<and> (p \<notin> retired S' \<longrightarrow> is_vol S' r \<longrightarrow>
        (\<exists>n b. holder S' r = Some (n, b) \<and> started S' p = Some n \<and> began S' p = Some b))"
  proof (cases "r \<in> conn S p")
    case False
    with conn_frame[OF e] r obtain n b where E: "e = Connected p r n b" by (auto split: if_splits)
    from connected_frame[OF e[unfolded E]] P(2) have
      f: "joined P S p r" "started S p = Some n" "began S p = Some b"
         "S' = S\<lparr>conn := (conn S)(p := insert r (conn S p)),
            holder := (if is_vol S r then (holder S)(r \<mapsto> (n, b)) else holder S)\<rparr>"
      unfolding here_def by blast+
    from f(1) have "obj S r \<noteq> None" unfolding joined_def by auto
    with f(2-4) show ?thesis by (auto simp: is_vol_def)
  next
    case True
    with I obtain y where y: "obj S r = Some y" unfolding inv_vol_def by blast
    from obj_stays[OF e y] P(1) obtain y' where y': "obj S' r = Some y'" "kind (cont y') = kind (cont y)"
      by auto
    have "\<exists>n b. holder S' r = Some (n, b) \<and> started S' p = Some n \<and> began S' p = Some b"
      if p: "p \<notin> retired S'" and v: "is_vol S' r"
    proof -
      have p0: "p \<notin> retired S" using retired_stays[OF e] p by blast
      have v0: "is_vol S r" using v y y' by (simp add: is_vol_def)
      from I True p0 v0 obtain n b where
        h: "holder S r = Some (n, b)" "started S p = Some n" "began S p = Some b"
        unfolding inv_vol_def by blast
      have sb: "started S' p = Some n" "began S' p = Some b"
        using started_step[OF e h(2)] began_step[OF e h(2,3)] by blast+
      from holder_frame[OF e] have "holder S' r = Some (n, b)"
      proof (elim disjE exE conjE)
        assume "holder S' = holder S" with h(1) show ?thesis by simp
      next
        fix q w m c assume E: "e = Connected q w m c" "is_vol S w" "holder S' = (holder S)(w \<mapsto> (m, c))"
        from connected_frame[OF e[unfolded E(1)]] P(3) E(2) have
          "holder S w = None \<or> holder S w = Some (m, c)" by blast
        with E(3) h(1) show ?thesis by (cases "w = r") auto
      next
        fix w m c z assume E: "e = Detached w m c z" "holder S' = (holder S)(w := None)"
        from detached_frame[OF e[unfolded E(1)]] True p0 have "w \<noteq> r" by blast
        with E(2) h(1) show ?thesis by simp
      qed
      with sb show ?thesis by blast
    qed
    with y' show ?thesis by blast
  qed
qed

lemma inv_vol_logs:
  "(L, S) \<in> logs P \<Longrightarrow> keep_kind P \<Longrightarrow> in_session P \<Longrightarrow> one_holder P \<Longrightarrow> inv_vol S"
proof (induction rule: logs.induct)
  case nil then show ?case by (simp add: inv_vol_def init_def)
next
  case snoc then show ?case using inv_vol_step by blast
qed

text \<open>P5f: all active instances connected to a volume run on one node, in one boot of it, and
  that node in that boot is the volume's holder.\<close>
theorem P5f:
  assumes "(L, S) \<in> logs P" "keep_kind P" "in_session P" "one_holder P" "is_vol S v"
    and "v \<in> conn S p" "p \<notin> retired S" "v \<in> conn S q" "q \<notin> retired S"
  shows "\<exists>n b. holder S v = Some (n, b) \<and> started S p = Some n \<and> began S p = Some b \<and>
     started S q = Some n \<and> began S q = Some b"
proof -
  have I: "inv_vol S" using inv_vol_logs[OF assms(1-4)] .
  from I assms(5-7) obtain n b where 1: "holder S v = Some (n, b)" "started S p = Some n" "began S p = Some b"
    unfolding inv_vol_def by blast
  from I assms(5,8,9) obtain m c where 2: "holder S v = Some (m, c)" "started S q = Some m" "began S q = Some c"
    unfolding inv_vol_def by blast
  from 1 2 show ?thesis by auto
qed

text \<open>A new state of a volume is recorded only by its holder, on an approved machine, in its
  current boot. So a machine that was cut off can confirm nothing after the volume moved.\<close>
theorem flush_by_holder:
  assumes L: "(L, S) \<in> logs P" and P: "one_holder P" and k: "k < length L" "L ! k = Flushed v n b f"
  shows "\<exists>Sk. (take k L, Sk) \<in> logs P \<and> holder Sk v = Some (n, b) \<and> node_ok Sk n \<and> cur Sk n = Some b"
proof -
  from position[OF L k(1)] k(2) obtain Sk Sk' where
    "(take k L, Sk) \<in> logs P" "accept_entry P Sk (Flushed v n b f) = Some Sk'" by auto
  with flushed_frame P show ?thesis by blast
qed

text \<open>The recorded state of a volume changes in no other way.\<close>
theorem fprint_only_by_flush:
  assumes e: "accept_entry P S e = Some S'" and f: "fprint S' v \<noteq> fprint S v"
  shows "\<exists>n b f. e = Flushed v n b f"
proof (cases e)
  case (Owner a k) with owner_frame[OF e[unfolded Owner]] f show ?thesis by (simp add: same_rest_def)
next
  case (Instance q s) with instance_frame[OF e[unfolded Instance]] f show ?thesis by auto
next
  case (GroupInstance g s M) with group_frame[OF e[unfolded GroupInstance]] f show ?thesis by auto
next
  case (Member m g n bs) with member_frame[OF e[unfolded Member]] f show ?thesis by auto
next
  case (Place q n) with place_frame[OF e[unfolded Place]] f show ?thesis by auto
next
  case (Retire q) with retire_frame[OF e[unfolded Retire]] f show ?thesis by auto
next
  case (Started q n bs) with started_frame[OF e[unfolded Started]] f show ?thesis by auto
next
  case (Connected q r n bs) with connected_frame[OF e[unfolded Connected]] f show ?thesis by auto
next
  case (Admitted h bs) with admitted_frame[OF e[unfolded Admitted]] f show ?thesis by auto
next
  case (Flushed w n bs g) with flushed_frame[OF e[unfolded Flushed]] f show ?thesis by (auto split: if_splits)
next
  case (Detached w n bs z) with detached_frame[OF e[unfolded Detached]] f show ?thesis by auto
qed

end
