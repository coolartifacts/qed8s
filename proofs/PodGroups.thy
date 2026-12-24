(* Pod groups (docs/SPEC.md D12, statement O13), for any number of groups, members and instances.

   A pod group is one VM that holds several pods of one owner. Only the guest kernel, which is
   untrusted, keeps these pods apart, and the platform can stop only the whole VM.

   Theorems.thy already covers group instances where a group behaves like a pod: O3 (one active
   instance of a group at its current version), O4, O5, P6/O6 and O9. This theory proves what is
   special about groups: who is in the VM. *)

theory PodGroups
  imports Theorems
begin

section \<open>Pods and their groups\<close>

lemma group_stays:
  assumes "accept_entry P S e = Some S'" "obj S x = Some y"
  shows "\<exists>y'. obj S' x = Some y' \<and> okey y' = okey y \<and> group_of (cont y') = group_of (cont y)"
proof (cases "\<exists>a k. e = Owner a k")
  case True
  with assms show ?thesis
    by (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)
next
  case False
  with obj_admits_step[OF assms(1)] assms(2) show ?thesis by auto
qed

lemma group_created:
  assumes "accept_entry P S e = Some S'" "obj S x = None" "obj S' x = Some y"
    "group_of (cont y) = Some s"
  shows "\<exists>z. obj S s = Some z \<and> okey z = okey y"
proof (cases "\<exists>a k. e = Owner a k")
  case True
  with assms show ?thesis
    by (auto simp: step_defs create_ok_def split: op.splits option.splits if_splits prod.splits)
next
  case False
  with obj_admits_step[OF assms(1)] assms(2,3) show ?thesis by auto
qed

text \<open>An object that names a group has the owner of that group. Members of an instance name its
  group. An instance ID that is not used yet has no members and no connections.\<close>
definition inv_grp :: "state \<Rightarrow> bool" where
  "inv_grp S \<longleftrightarrow>
    (\<forall>m y s. obj S m = Some y \<longrightarrow> group_of (cont y) = Some s \<longrightarrow>
       (\<exists>x. obj S s = Some x \<and> okey x = okey y)) \<and>
    (\<forall>g m w. membs S g m = Some w \<longrightarrow> (\<exists>s v sp. inst S g = Some (s, v, sp) \<and> names S m s)) \<and>
    (\<forall>g. inst S g = None \<longrightarrow> conn S g = {})"

lemma inv_grp_init: "inv_grp init" by (simp add: inv_grp_def init_def)

text \<open>What an entry changes in the member lists and the connections.\<close>
lemma membs_frame:
  assumes e: "accept_entry P S e = Some S'"
  shows "membs S' = membs S \<or>
    (\<exists>g s M. e = GroupInstance g s M \<and> membs S' = (membs S)(g := map_of M)) \<or>
    (\<exists>m g n bs w. e = Member m g n bs \<and> membs S' = (membs S)(g := (membs S g)(m \<mapsto> w)))"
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

lemma conn_frame:
  assumes e: "accept_entry P S e = Some S'"
  shows "conn S' = conn S \<or>
    (\<exists>g r n bs. e = Connected g r n bs \<and> conn S' = (conn S)(g := insert r (conn S g)))"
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

lemma names_stays: "accept_entry P S e = Some S' \<Longrightarrow> names S m s \<Longrightarrow> names S' m s"
  unfolding names_def using group_stays by fastforce

lemma inv_grp_step:
  assumes I: "inv_grp S" and e: "accept_entry P S e = Some S'"
  shows "inv_grp S'"
proof -
  have I1: "\<And>m y s. obj S m = Some y \<Longrightarrow> group_of (cont y) = Some s \<Longrightarrow>
       \<exists>x. obj S s = Some x \<and> okey x = okey y"
   and I2: "\<And>g m w. membs S g m = Some w \<Longrightarrow> \<exists>s v sp. inst S g = Some (s, v, sp) \<and> names S m s"
   and I3: "\<And>g. inst S g = None \<Longrightarrow> conn S g = {}"
    using I unfolding inv_grp_def by blast+
  have old: "\<exists>s v sp. inst S' g = Some (s, v, sp) \<and> names S' m s" if a: "membs S g m = Some w" for g m w
  proof -
    from I2[OF a] obtain s v sp where "inst S g = Some (s, v, sp)" "names S m s" by blast
    with inst_stays[OF e] names_stays[OF e] show ?thesis by blast
  qed
  have 1: "\<exists>x. obj S' s = Some x \<and> okey x = okey y"
    if y: "obj S' m = Some y" "group_of (cont y) = Some s" for m y s
  proof (cases "obj S m")
    case None
    from group_created[OF e None y] obtain z where z: "obj S s = Some z" "okey z = okey y" by blast
    from group_stays[OF e z(1)] z(2) show ?thesis by auto
  next
    case (Some y0)
    from group_stays[OF e Some] y have y0: "okey y = okey y0" "group_of (cont y0) = Some s" by auto
    from I1[OF Some y0(2)] obtain x where x: "obj S s = Some x" "okey x = okey y0" by blast
    from group_stays[OF e x(1)] x(2) y0(1) show ?thesis by auto
  qed
  have 2: "\<exists>s v sp. inst S' g = Some (s, v, sp) \<and> names S' m s"
    if a: "membs S' g m = Some w" for g m w
  proof (cases "membs S g m = Some w")
    case True then show ?thesis by (rule old)
  next
    case False
    from membs_frame[OF e] show ?thesis
    proof (elim disjE exE conjE)
      assume "membs S' = membs S" with a False show ?thesis by simp
    next
      fix g' s M assume E: "e = GroupInstance g' s M" "membs S' = (membs S)(g' := map_of M)"
      with a False have g: "g' = g" "(m, w) \<in> set M" by (auto split: if_splits dest: map_of_SomeD)
      from group_frame[OF e[unfolded E(1)]] obtain x sp where
        f: "\<forall>(m, w) \<in> set M. current S m w \<and> names S m s" "obj S s = Some x"
           "S' = S\<lparr>inst := (inst S)(g' \<mapsto> (s, ver x, sp)), membs := (membs S)(g' := map_of M)\<rparr>"
        by blast
      from f(1) g(2) have "names S m s" by auto
      moreover have "inst S' g = Some (s, ver x, sp)" using f(3) g(1) by simp
      ultimately show ?thesis using names_stays[OF e] by blast
    next
      fix m' g' n bs w' assume E: "e = Member m' g' n bs" "membs S' = (membs S)(g' := (membs S g')(m' \<mapsto> w'))"
      with a False have g: "g' = g" "m' = m" by (auto split: if_splits)
      from member_frame[OF e[unfolded E(1)]] g obtain s v sp where
        "inst S g = Some (s, v, sp)" "names S m s" by blast
      with inst_stays[OF e] names_stays[OF e] show ?thesis by blast
    qed
  qed
  have 3: "conn S' g = {}" if a: "inst S' g = None" for g
  proof -
    have n: "inst S g = None" using inst_stays[OF e] a by (cases "inst S g") auto
    from conn_frame[OF e] show ?thesis
    proof (elim disjE exE conjE)
      assume "conn S' = conn S" with I3[OF n] show ?thesis by simp
    next
      fix g' r k bs assume E: "e = Connected g' r k bs" "conn S' = (conn S)(g' := insert r (conn S g'))"
      from connected_frame[OF e[unfolded E(1)]] have "joined P S g' r" by blast
      then have "g' \<noteq> g" using n unfolding joined_def by auto
      with E(2) I3[OF n] show ?thesis by simp
    qed
  qed
  show ?thesis unfolding inv_grp_def using 1 2 3 by blast
qed

lemma inv_grp_logs: "(L, S) \<in> logs P \<Longrightarrow> inv_grp S"
  by (induction rule: logs.induct) (auto intro: inv_grp_init inv_grp_step)

text \<open>A member is never taken off the list of an instance.\<close>
lemma membs_stay:
  assumes I: "inv_grp S" and e: "accept_entry P S e = Some S'" and m: "membs S g m = Some w"
  shows "membs S' g m = Some w"
proof -
  from membs_frame[OF e] show ?thesis
  proof (elim disjE exE conjE)
    assume "membs S' = membs S" with m show ?thesis by simp
  next
    fix g' s M assume E: "e = GroupInstance g' s M" "membs S' = (membs S)(g' := map_of M)"
    from group_frame[OF e[unfolded E(1)]] have "inst S g' = None" by blast
    moreover have "inst S g \<noteq> None" using I m unfolding inv_grp_def by fastforce
    ultimately have "g' \<noteq> g" by auto
    with E(2) m show ?thesis by simp
  next
    fix m' g' n bs w' assume E: "e = Member m' g' n bs" "membs S' = (membs S)(g' := (membs S g')(m' \<mapsto> w'))"
    from member_frame[OF e[unfolded E(1)]] have "membs S g' m' = None" by blast
    with m have "\<not> (g' = g \<and> m' = m)" by auto
    with E(2) m show ?thesis by auto
  qed
qed

lemma later_membs:
  "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> inv_grp S \<Longrightarrow> membs S g m = Some w \<Longrightarrow> inv_grp S' \<and> membs S' g m = Some w"
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step S1 S2)
  from step.hyps(2) obtain e where e: "accept_entry P S1 e = Some S2" by (auto simp: Theorems.step_def)
  from step show ?case using inv_grp_step[OF _ e] membs_stay[OF _ e] by blast
qed

section \<open>Every member was wanted when it came in, and at every connection\<close>

text \<open>The log part of O13a and O13c. For each member of a started group instance there is a
  moment in the log (the state after its first k entries) at which it was a member of the started
  instance and the whole instance was desired: the group and every member live and current.
  For each network or volume of the instance there is also such a moment at which the instance
  was joined to it.\<close>
definition seen :: "params \<Rightarrow> entry list \<Rightarrow> iid \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> state \<Rightarrow> node \<Rightarrow> bool" where
  "seen P L g m w Sk n \<longleftrightarrow>
     (\<exists>k \<le> length L. (take k L, Sk) \<in> logs P) \<and> membs Sk g m = Some w \<and> desired P Sk n g"

lemma seen_more: assumes "seen P L g m w Sk n" shows "seen P (L @ [e]) g m w Sk n"
proof -
  from assms obtain k where k: "k \<le> length L" "(take k L, Sk) \<in> logs P"
    "membs Sk g m = Some w" "desired P Sk n g" unfolding seen_def by blast
  from k(1) have "take k (L @ [e]) = take k L" "k \<le> length (L @ [e])" by simp_all
  with k show ?thesis unfolding seen_def by metis
qed

lemma seen_now: "(L, S) \<in> logs P \<Longrightarrow> membs S g m = Some w \<Longrightarrow> desired P S n g \<Longrightarrow> seen P L g m w S n"
  unfolding seen_def by (intro conjI exI[of _ "length L"]) auto

lemma desired_member:
  assumes e: "accept_entry P S (Member m g n bs) = Some S'" shows "desired P S' n g"
proof -
  from member_frame[OF e] obtain y where f: "obj S m = Some y" "live y" "desired P S n g"
    "S' = S\<lparr>membs := (membs S)(g := (membs S g)(m \<mapsto> ver y))\<rparr>" by blast
  then show ?thesis unfolding desired_def current_def node_ok_def by auto
qed

lemma seen_started:
  assumes "(L, S) \<in> logs P" "keep_kind P"
  shows "membs S g m = Some w \<Longrightarrow> started S g = Some n \<Longrightarrow>
    \<exists>Sk. seen P L g m w Sk n \<and> started Sk g = Some n"
  using assms
proof (induction arbitrary: m w rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  note e = snoc.hyps(2)
  have now: "(L @ [e], S') \<in> logs P" using logs.snoc[OF snoc.hyps] .
  have str: "inv_struct P S" using inv_struct_logs[OF snoc.hyps(1) snoc.prems(3)] .
  show ?case
  proof (cases "started S g = Some n")
    case False
    with entry_frame(2)[OF e] snoc.prems(2) obtain bs where E: "e = Started g n bs" by (auto split: if_splits)
    from started_frame[OF e[unfolded E]] have f: "desired P S n g"
      "S' = S\<lparr>started := (started S)(g \<mapsto> n), began := (began S)(g \<mapsto> bs)\<rparr>" by blast+
    then have "desired P S' n g" by (simp add: desired_def current_def node_ok_def)
    from seen_now[OF now snoc.prems(1) this] snoc.prems(2) show ?thesis by blast
  next
    case st: True
    show ?thesis
    proof (cases "membs S g m = Some w")
      case True
      from snoc.IH[OF True st snoc.prems(3)] seen_more show ?thesis by blast
    next
      case False
      have pl: "placed S g = Some n" and ins: "inst S g \<noteq> None"
        using str st unfolding inv_struct_def by blast+
      from membs_frame[OF e] show ?thesis
      proof (elim disjE exE conjE)
        assume "membs S' = membs S" with False snoc.prems(1) show ?thesis by simp
      next
        fix g' s M assume E: "e = GroupInstance g' s M" "membs S' = (membs S)(g' := map_of M)"
        from group_frame[OF e[unfolded E(1)]] ins have "g' \<noteq> g" by auto
        with E(2) False snoc.prems(1) show ?thesis by simp
      next
        fix m' g' n' bs w' assume E: "e = Member m' g' n' bs"
          "membs S' = (membs S)(g' := (membs S g')(m' \<mapsto> w'))"
        with False snoc.prems(1) have g: "g' = g" by (auto split: if_splits)
        from member_frame[OF e[unfolded E(1)]] g have "desired P S n' g" by blast
        with pl have "n' = n" unfolding desired_def by auto
        with desired_member[OF e[unfolded E(1)]] g have "desired P S' n g" by simp
        from seen_now[OF now snoc.prems(1) this] snoc.prems(2) show ?thesis by blast
      qed
    qed
  qed
qed

lemma seen_joined:
  assumes "(L, S) \<in> logs P" "connect_wanted P"
  shows "membs S g m = Some w \<Longrightarrow> r \<in> conn S g \<Longrightarrow>
    \<exists>Sk n. seen P L g m w Sk n \<and> joined P Sk g r"
  using assms
proof (induction arbitrary: m w r rule: logs.induct)
  case nil then show ?case by (simp add: init_def)
next
  case (snoc L S e S')
  note e = snoc.hyps(2)
  have now: "(L @ [e], S') \<in> logs P" using logs.snoc[OF snoc.hyps] .
  have I: "inv_grp S" using inv_grp_logs[OF snoc.hyps(1)] .
  show ?case
  proof (cases "r \<in> conn S g")
    case False
    with conn_frame[OF e] snoc.prems(2) obtain n bs where E: "e = Connected g r n bs"
      by (auto split: if_splits)
    from connected_frame[OF e[unfolded E]] snoc.prems(3) have f: "joined P S g r" "desired P S n g"
      "S' = S\<lparr>conn := (conn S)(g := insert r (conn S g)),
        holder := (if is_vol S r then (holder S)(r \<mapsto> (n, bs)) else holder S)\<rparr>" by blast+
    then have "joined P S' g r" "desired P S' n g" by (simp_all add: desired_def current_def joined_def node_ok_def)
    with seen_now[OF now snoc.prems(1)] show ?thesis by blast
  next
    case cn: True
    show ?thesis
    proof (cases "membs S g m = Some w")
      case True
      from snoc.IH[OF True cn snoc.prems(3)] seen_more show ?thesis by blast
    next
      case False
      from membs_frame[OF e] show ?thesis
      proof (elim disjE exE conjE)
        assume "membs S' = membs S" with False snoc.prems(1) show ?thesis by simp
      next
        fix g' s M assume E: "e = GroupInstance g' s M" "membs S' = (membs S)(g' := map_of M)"
        from group_frame[OF e[unfolded E(1)]] I cn have "g' \<noteq> g" unfolding inv_grp_def by auto
        with E(2) False snoc.prems(1) show ?thesis by simp
      next
        fix m' g' n' bs w' assume E: "e = Member m' g' n' bs"
          "membs S' = (membs S)(g' := (membs S g')(m' \<mapsto> w'))"
        with False snoc.prems(1) have g: "g' = g" by (auto split: if_splits)
        from member_frame[OF e[unfolded E(1)]] g cn obtain z where
          f: "joined P S g r" "S' = S\<lparr>membs := z\<rparr>" by blast
        then have "joined P S' g r" by (simp add: joined_def)
        moreover have "desired P S' n' g" using desired_member[OF e[unfolded E(1)]] g by simp
        ultimately show ?thesis using seen_now[OF now snoc.prems(1)] by blast
      qed
    qed
  qed
qed

text \<open>The approval behind joined was signed by the owner of the network or volume, and it names
  the group (the source of the instance), not one of its pods.\<close>
lemma joined_signed:
  assumes "inv_own P S" "joined P S g r"
  shows "\<exists>s v sp x y k. inst S g = Some (s, v, sp) \<and> obj S s = Some x \<and> obj S r = Some y \<and>
     live y \<and> is_res (cont y) \<and> (r, k) \<in> uses sp \<and> (named_owner P \<longrightarrow> k = okey y) \<and>
     (okey x = okey y \<or>
      (\<exists>u z k'. obj S u = Some z \<and> live z \<and> cont z = CUse r s k' \<and> okey z = okey y \<and>
         (named_owner P \<longrightarrow> k' = okey x)))"
proof -
  have own: "\<And>u z r' t' q'. obj S u = Some z \<Longrightarrow> cont z = CUse r' t' q' \<Longrightarrow>
      \<exists>y. obj S r' = Some y \<and> is_res (cont y) \<and> okey y = okey z"
    using assms(1) unfolding inv_own_def by blast
  from assms(2) obtain s v sp x y k where
    j: "inst S g = Some (s, v, sp)" "obj S s = Some x" "obj S r = Some y" "live y"
       "is_res (cont y)" "(r, k) \<in> uses sp" "named_owner P \<longrightarrow> k = okey y"
       "okey x = okey y \<or> (\<exists>u z k'. obj S u = Some z \<and> live z \<and> cont z = CUse r s k' \<and>
          (named_owner P \<longrightarrow> k' = okey x))"
    unfolding joined_def by blast
  from j(8) have "okey x = okey y \<or>
      (\<exists>u z k'. obj S u = Some z \<and> live z \<and> cont z = CUse r s k' \<and> okey z = okey y \<and>
         (named_owner P \<longrightarrow> k' = okey x))"
  proof
    assume "\<exists>u z k'. obj S u = Some z \<and> live z \<and> cont z = CUse r s k' \<and> (named_owner P \<longrightarrow> k' = okey x)"
    then obtain u z k' where u: "obj S u = Some z" "live z" "cont z = CUse r s k'"
      "named_owner P \<longrightarrow> k' = okey x" by blast
    from own[OF u(1,3)] j(3) have "okey z = okey y" by auto
    with u show ?thesis by blast
  qed simp
  with j(1-7) show ?thesis by blast
qed

section \<open>The pods in a running VM\<close>

lemma conn_stay: "accept_entry P S e = Some S' \<Longrightarrow> r \<in> conn S g \<Longrightarrow> r \<in> conn S' g"
  using conn_frame by fastforce

lemma later_conn: "(step P)\<^sup>*\<^sup>* S S' \<Longrightarrow> r \<in> conn S g \<Longrightarrow> r \<in> conn S' g"
  by (induction rule: rtranclp_induct) (auto simp: Theorems.step_def dest: conn_stay)

lemma at_end: "(L, S) \<in> logs P \<Longrightarrow> k < length L \<Longrightarrow>
    \<exists>Sk Sk'. accept_entry P Sk (L ! k) = Some Sk' \<and> inv_grp Sk' \<and> (step P)\<^sup>*\<^sup>* Sk' S"
proof -
  assume L: "(L, S) \<in> logs P" and k: "k < length L"
  from position[OF L k] obtain Sk Sk' where p: "accept_entry P Sk (L ! k) = Some Sk'"
    "(take (Suc k) L, Sk') \<in> logs P" by blast
  have "(take (length L) L, S) \<in> logs P" using L by simp
  from ordered[OF p(2) this] k have "(step P)\<^sup>*\<^sup>* Sk' S" by simp
  with p inv_grp_logs[OF p(2)] show ?thesis by blast
qed

lemma member_log: "(L, S) \<in> logs P \<Longrightarrow> k < length L \<Longrightarrow> L ! k = Member m g n bs \<Longrightarrow> membs S g m \<noteq> None"
proof -
  assume L: "(L, S) \<in> logs P" and k: "k < length L" "L ! k = Member m g n bs"
  from at_end[OF L k(1)] k(2) obtain Sk Sk' where p: "accept_entry P Sk (Member m g n bs) = Some Sk'"
    "inv_grp Sk'" "(step P)\<^sup>*\<^sup>* Sk' S" by auto
  from member_frame[OF p(1)] obtain w where "membs Sk' g m = Some w" by fastforce
  from later_membs[OF p(3,2) this] show ?thesis by simp
qed

lemma connected_log: "(L, S) \<in> logs P \<Longrightarrow> k < length L \<Longrightarrow> L ! k = Connected g r n bs \<Longrightarrow> r \<in> conn S g"
proof -
  assume L: "(L, S) \<in> logs P" and k: "k < length L" "L ! k = Connected g r n bs"
  from at_end[OF L k(1)] k(2) obtain Sk Sk' where p: "accept_entry P Sk (Connected g r n bs) = Some Sk'"
    "(step P)\<^sup>*\<^sup>* Sk' S" by auto
  from connected_frame[OF p(1)] have "r \<in> conn Sk' g" by simp
  from later_conn[OF p(2) this] show ?thesis .
qed

text \<open>O13d: every pod alive in a group's VM is in the instance's member list in the log, and the
  VM is one that the node agent started.\<close>
theorem O13d:
  assumes "s \<in> runs P" "keep_kind P" "(n, g, m) \<in> alive s"
  shows "(n, g) \<in> running s \<and> membs (st s) g m \<noteq> None"
  using assms
proof (induction arbitrary: n g m rule: runs.induct)
  case r0 then show ?case by (simp add: sys0_def)
next
  case (append s e S')
  have "(log s, st s) \<in> logs P" using inv_runsD(1)[OF inv_runs_step[OF append.hyps(1)]] .
  note I = inv_grp_logs[OF this]
  from append.prems(2) have "(n, g, m) \<in> alive s" by simp
  from append.IH[OF append.prems(1) this] obtain w where "(n, g) \<in> running s" "membs (st s) g m = Some w"
    by auto
  with membs_stay[OF I append.hyps(2)] show ?case by simp
next
  case (reboot s b n') then show ?case by auto
next
  case (start s p n') then show ?case by auto
next
  case (kill s n' p) then show ?case by auto
next
  case (guest_end s n' g' m') then show ?case by auto
next
  case (add s k m' g' n' b)
  have L: "(log s, st s) \<in> logs P" using inv_runsD(1)[OF inv_runs_step[OF add.hyps(1)]] .
  from member_log[OF L add.hyps(2,3)] add.IH[OF add.prems(1)] add.prems(2) add.hyps(6) show ?case by auto
next
  case deliver then show ?case by auto
next
  case connect then show ?case by auto
next
  case admit then show ?case by auto
qed

text \<open>O13b: every pod alive in a group's VM names that group, and has the group's owner.\<close>
theorem O13b:
  assumes "s \<in> runs P" "keep_kind P" "(n, g, m) \<in> alive s"
  shows "\<exists>grp v sp x y. inst (st s) g = Some (grp, v, sp) \<and> obj (st s) grp = Some x \<and>
     obj (st s) m = Some y \<and> group_of (cont y) = Some grp \<and> okey y = okey x"
proof -
  have L: "(log s, st s) \<in> logs P" using inv_runsD(1)[OF inv_runs_step[OF assms(1)]] .
  from O13d[OF assms] obtain w where w: "membs (st s) g m = Some w" by blast
  from inv_grp_logs[OF L] w obtain grp v sp where
    a: "inst (st s) g = Some (grp, v, sp)" "names (st s) m grp" unfolding inv_grp_def by blast
  from a(2) obtain y where y: "obj (st s) m = Some y" "group_of (cont y) = Some grp"
    unfolding names_def by blast
  with inv_grp_logs[OF L] obtain x where "obj (st s) grp = Some x" "okey x = okey y"
    unfolding inv_grp_def by blast
  with a(1) y show ?thesis by auto
qed

text \<open>O13a: for every pod alive in a group's VM there was a moment in the log, after the
  Started entry of the VM, at which the pod was a member and the whole instance was desired:
  the group live at its version, and every member, this pod included, live at its version.\<close>
theorem O13a:
  assumes "s \<in> runs P" "keep_kind P" "(n, g, m) \<in> alive s"
  shows "\<exists>k Sk w. k \<le> length (log s) \<and> (take k (log s), Sk) \<in> logs P \<and>
     started Sk g = Some n \<and> membs Sk g m = Some w \<and> current Sk m w \<and> desired P Sk n g"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from O13d[OF assms] obtain w where w: "(n, g) \<in> running s" "membs (st s) g m = Some w" by blast
  from seen_started[OF D(1) assms(2) w(2) D(2)[OF w(1)]] obtain Sk where
    "seen P (log s) g m w Sk n" "started Sk g = Some n" by blast
  then show ?thesis unfolding seen_def desired_def by blast
qed

text \<open>O13c: if the VM of a group instance was connected to a network or volume r, then for
  every pod alive in it there was a moment in the log at which the pod was a current member, the
  whole instance was desired, r was live and declared by the group, and r's owner owned the
  group or had a live approval signed that names the group. This also holds for pods that
  joined the VM after the connection, and for pods that were there before.\<close>
theorem O13c:
  assumes "s \<in> runs P" "keep_kind P" "no_kc_admit P" "connect_wanted P"
    and "(n, g, m) \<in> alive s" "(Connect n' g r c, t) \<in> set (evs s)"
  shows "\<exists>k Sk w nd grp v sp x y q. k \<le> length (log s) \<and> (take k (log s), Sk) \<in> logs P \<and>
     membs Sk g m = Some w \<and> current Sk m w \<and> desired P Sk nd g \<and>
     inst Sk g = Some (grp, v, sp) \<and> obj Sk grp = Some x \<and> obj Sk r = Some y \<and>
     live y \<and> is_res (cont y) \<and> (r, q) \<in> uses sp \<and> (named_owner P \<longrightarrow> q = okey y) \<and>
     (okey x = okey y \<or>
      (\<exists>u z q'. obj Sk u = Some z \<and> live z \<and> cont z = CUse r grp q' \<and> okey z = okey y \<and>
         (named_owner P \<longrightarrow> q' = okey x)))"
proof -
  note D = inv_runsD[OF inv_runs_step[OF assms(1)]]
  from O13d[OF assms(1,2,5)] obtain w where w: "membs (st s) g m = Some w" by blast
  from D(6)[OF assms(6)] D(3)[OF assms(6)] obtain bs where "c < length (log s)" "log s ! c = Connected g r n' bs"
    by auto
  from connected_log[OF D(1) this] have "r \<in> conn (st s) g" .
  from seen_joined[OF D(1) assms(4) w this] obtain Sk nd where
    a: "seen P (log s) g m w Sk nd" "joined P Sk g r" by blast
  from a(1) obtain k where k: "k \<le> length (log s)" "(take k (log s), Sk) \<in> logs P"
    "membs Sk g m = Some w" "desired P Sk nd g" unfolding seen_def by blast
  then have "current Sk m w" unfolding desired_def by blast
  with k joined_signed[OF inv_own_logs[OF k(2) assms(2,3)] a(2)] show ?thesis by blast
qed

section \<open>Rule 8 for groups\<close>

text \<open>The three entries by which something new happens in a group's VM.\<close>
definition acts_on :: "params \<Rightarrow> entry \<Rightarrow> iid \<Rightarrow> bool" where
  "acts_on P e g \<longleftrightarrow> (\<exists>n bs. e = Started g n bs) \<or> (\<exists>m n bs. e = Member m g n bs) \<or>
     (connect_wanted P \<and> (\<exists>r n bs. e = Connected g r n bs))"

lemma acts_on_desired:
  assumes "accept_entry P S e = Some S'" "acts_on P e g" shows "\<exists>n. desired P S n g"
  using assms(2) unfolding acts_on_def
proof (elim disjE exE conjE)
  fix n bs assume "e = Started g n bs" with assms(1) started_frame show ?thesis by blast
next
  fix m n bs assume "e = Member m g n bs" with assms(1) member_frame show ?thesis by blast
next
  fix r n bs assume "connect_wanted P" "e = Connected g r n bs"
  with assms(1) connected_frame show ?thesis by blast
qed

text \<open>Once an update or delete of the group is committed, instances made before it are not
  started, get no new member, and are not connected.\<close>
theorem no_action_after_group_change:
  assumes L: "(L, S) \<in> logs P"
    and i: "i < length L" "L ! i = GroupInstance g s M"
    and j: "i < j" "j < length L" "L ! j = Owner a key" "aobj a = s"
           "aop a = Update c \<or> aop a = Delete"
    and k: "k < length L" "acts_on P (L ! k) g"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(3) k(2) unfolding acts_on_def by auto
  ultimately have kj: "j < k" by simp
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  from acts_on_desired[OF pk(2) k(2)] obtain n where "desired P Sk n g" by blast
  with not_desired_after_change[OF L i(1) disjI2[OF i(2)] j kj pk(1)] show False by blast
qed

text \<open>The same once an update or delete of any member is committed. So a removed or changed pod
  ends the VM for everyone in it: the instance can only be retired, and replaced by a new one.\<close>
theorem no_action_after_member_change:
  assumes L: "(L, S) \<in> logs P"
    and i: "i < length L" "(\<exists>s M w. L ! i = GroupInstance g s M \<and> (m, w) \<in> set M) \<or>
                            (\<exists>n bs. L ! i = Member m g n bs)"
    and j: "i < j" "j < length L" "L ! j = Owner a key" "aobj a = m"
           "aop a = Update c \<or> aop a = Delete"
    and k: "k < length L" "acts_on P (L ! k) g"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(3) k(2) unfolding acts_on_def by auto
  ultimately have kj: "j < k" by simp
  from position[OF L i(1)] obtain Si Si' where
    pi: "accept_entry P Si (L ! i) = Some Si'" "(take (Suc i) L, Si') \<in> logs P" by blast
  from i(2) have "\<exists>x. membs Si' g m = Some (ver x) \<and> obj Si' m = Some x"
  proof (elim disjE exE conjE)
    fix s M w assume E: "L ! i = GroupInstance g s M" "(m, w) \<in> set M"
    from group_frame[OF pi(1)[unfolded E(1)]] E(2) have
      f: "distinct (map fst M)" "current Si m w" "membs Si' g = map_of M" "obj Si' = obj Si" by auto
    from f(1) E(2) have "map_of M m = Some w" by simp
    with f show ?thesis unfolding current_def by auto
  next
    fix n bs assume E: "L ! i = Member m g n bs"
    from member_frame[OF pi(1)[unfolded E]] show ?thesis by auto
  qed
  then obtain x where x: "membs Si' g m = Some (ver x)" "obj Si' m = Some x" by blast
  from position[OF L j(2)] j(3) obtain Sj Sj' where
    pj: "(take j L, Sj) \<in> logs P" "accept_entry P Sj (Owner a key) = Some Sj'"
        "(take (Suc j) L, Sj') \<in> logs P" by auto
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  have o1: "(step P)\<^sup>*\<^sup>* Si' Sj" using ordered[OF pi(2) pj(1)] j(1) by simp
  have o2: "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(3) pk(1)] kj by simp
  have o3: "(step P)\<^sup>*\<^sup>* Si' Sk" using ordered[OF pi(2) pk(1)] j(1) kj by simp
  have "membs Sk g m = Some (ver x)" using later_membs[OF o3 inv_grp_logs[OF pi(2)] x(1)] by blast
  moreover from acts_on_desired[OF pk(2) k(2)] obtain n where "desired P Sk n g" by blast
  ultimately have "current Sk m (ver x)" unfolding desired_def by blast
  then obtain z where z: "obj Sk m = Some z" "live z" "ver z = ver x" unfolding current_def by blast
  from later_obj[OF o1 x(2)] obtain y where y: "obj Sj m = Some y" "ver x \<le> ver y" by blast
  from change_moves[OF pj(2) j(5)] j(4) y(1) obtain y' where
    y': "obj Sj' m = Some y'" "ver y < ver y' \<or> \<not> live y'" by auto
  from later_obj[OF o2 y'(1)] z have "ver y' \<le> ver x" "live y'" by auto
  with y'(2) y(2) show False by simp
qed

text \<open>After the instance is retired, nothing new happens in its VM.\<close>
theorem no_action_after_group_retire:
  assumes L: "(L, S) \<in> logs P" and j: "j < length L" "L ! j = Retire g"
    and k: "k < length L" "acts_on P (L ! k) g"
  shows "k < j"
proof (rule ccontr)
  assume "\<not> k < j"
  moreover have "k \<noteq> j" using j(2) k(2) unfolding acts_on_def by auto
  ultimately have kj: "j < k" by simp
  from position[OF L j(1)] j(2) obtain Sj Sj' where
    pj: "accept_entry P Sj (Retire g) = Some Sj'" "(take (Suc j) L, Sj') \<in> logs P" by auto
  from position[OF L k(1)] obtain Sk Sk' where
    pk: "(take k L, Sk) \<in> logs P" "accept_entry P Sk (L ! k) = Some Sk'" by blast
  from acts_on_desired[OF pk(2) k(2)] have "g \<notin> retired Sk" unfolding desired_def by blast
  moreover have "g \<in> retired Sj'" using retire_frame[OF pj(1)] by simp
  moreover have "(step P)\<^sup>*\<^sup>* Sj' Sk" using ordered[OF pj(2) pk(1)] kj by simp
  ultimately show False using later_retired by blast
qed

section \<open>Never more members than the owner signed\<close>

definition inv_max :: "state \<Rightarrow> bool" where
  "inv_max S \<longleftrightarrow> (\<forall>g s v sp x. inst S g = Some (s, v, sp) \<longrightarrow> obj S s = Some x \<longrightarrow> ver x = v \<longrightarrow>
     finite (dom (membs S g)) \<and> card (dom (membs S g)) \<le> max_members (cont x))"

lemma same_version:
  assumes e: "accept_entry P S e = Some S'" and x: "obj S s = Some y" "obj S' s = Some x" "ver x = ver y"
  shows "cont x = cont y"
proof (cases "\<exists>a k. e = Owner a k")
  case True
  with assms show ?thesis
    by (auto simp: step_defs split: op.splits option.splits if_splits prod.splits)
next
  case False with obj_admits_step[OF e] x show ?thesis by auto
qed

lemma inv_max_step:
  assumes I: "inv_struct P S" and G: "inv_grp S" and M: "inv_max S"
    and e: "accept_entry P S e = Some S'"
  shows "inv_max S'"
  unfolding inv_max_def
proof (intro allI impI)
  fix g s v sp x assume a: "inst S' g = Some (s, v, sp)" "obj S' s = Some x" "ver x = v"
  let ?ok = "\<lambda>D. finite D \<and> card D \<le> max_members (cont x)"
  have before: "?ok (dom (membs S g))" if i: "inst S g = Some (s, v, sp)"
  proof -
    from I i obtain y where y: "obj S s = Some y" "v \<le> ver y" unfolding inv_struct_def by blast
    from obj_stays[OF e y(1)] a(2) have "ver y \<le> ver x" by auto
    with y(2) a(3) have "ver x = ver y" by simp
    with same_version[OF e y(1) a(2)] M i y(1) a(3) show ?thesis unfolding inv_max_def by auto
  qed
  show "?ok (dom (membs S' g))"
  proof (cases "inst S g")
    case (Some z)
    with inst_stays[OF e Some] a(1) have i: "inst S g = Some (s, v, sp)" by simp
    from membs_frame[OF e] show ?thesis
    proof (elim disjE exE conjE)
      assume "membs S' = membs S" with before[OF i] show ?thesis by simp
    next
      fix g' s' M' assume E: "e = GroupInstance g' s' M'" "membs S' = (membs S)(g' := map_of M')"
      from group_frame[OF e[unfolded E(1)]] Some have "g' \<noteq> g" by auto
      with E(2) before[OF i] show ?thesis by simp
    next
      fix m g' n bs w assume E: "e = Member m g' n bs" "membs S' = (membs S)(g' := (membs S g')(m \<mapsto> w))"
      show ?thesis
      proof (cases "g' = g")
        case False with E(2) before[OF i] show ?thesis by simp
      next
        case True
        from member_frame[OF e[unfolded E(1) True]] i obtain z' where
          f: "\<forall>x. obj S s = Some x \<longrightarrow> card (dom (membs S g)) < max_members (cont x)"
             "S' = S\<lparr>membs := z'\<rparr>" by auto
        from f(2) a(2) have "obj S s = Some x" by simp
        with f(1) have "card (dom (membs S g)) < max_members (cont x)" by blast
        moreover have "dom (membs S' g) = insert m (dom (membs S g))" using E(2) True by auto
        ultimately show ?thesis using before[OF i] by (simp add: card_insert_if)
      qed
    qed
  next
    case None
    have none: "membs S g = Map.empty"
    proof
      fix m show "membs S g m = None" using G None unfolding inv_grp_def by (cases "membs S g m") fastforce+
    qed
    from membs_frame[OF e] show ?thesis
    proof (elim disjE exE conjE)
      assume "membs S' = membs S" with none show ?thesis by simp
    next
      fix g' s' M' assume E: "e = GroupInstance g' s' M'" "membs S' = (membs S)(g' := map_of M')"
      show ?thesis
      proof (cases "g' = g")
        case False with E(2) none show ?thesis by simp
      next
        case True
        from group_frame[OF e[unfolded E(1) True]] obtain x' sp' where
          f: "obj S s' = Some x'" "length M' \<le> max_members (cont x')"
             "S' = S\<lparr>inst := (inst S)(g \<mapsto> (s', ver x', sp')), membs := (membs S)(g := map_of M')\<rparr>"
          by blast
        with a have "x = x'" by auto
        moreover have "card (dom (map_of M')) \<le> length M'"
          by (metis card_length dom_map_of_conv_image_fst length_map set_map)
        ultimately show ?thesis using f E(2) True by (simp add: finite_dom_map_of)
      qed
    next
      fix m g' n bs w assume E: "e = Member m g' n bs" "membs S' = (membs S)(g' := (membs S g')(m \<mapsto> w))"
      from member_frame[OF e[unfolded E(1)]] None have "g' \<noteq> g" by auto
      with E(2) none show ?thesis by simp
    qed
  qed
qed

text \<open>While an instance is at the current version of its group, it never has more members than
  the group declares, also after pods have joined.\<close>
theorem group_size:
  assumes "(L, S) \<in> logs P" "keep_kind P"
    and "inst S g = Some (s, ver x, sp)" "obj S s = Some x"
  shows "card (dom (membs S g)) \<le> max_members (cont x)"
proof -
  have "inv_max S" using assms(1,2)
  proof (induction rule: logs.induct)
    case nil then show ?case by (simp add: inv_max_def init_def)
  next
    case (snoc L S e S')
    then show ?case using inv_max_step[OF inv_struct_logs inv_grp_logs] by blast
  qed
  with assms(3,4) show ?thesis unfolding inv_max_def by blast
qed

text \<open>At most one active instance of a group at its current version, so no pod of the group runs
  twice in VMs of that version.\<close>
theorem one_group_instance:
  assumes "(L, S) \<in> logs P" "keep_kind P" "obj S s = Some x" "is_group (cont x)"
  shows "card (active S s (ver x)) \<le> 1"
  using O3_O4(1)[OF assms(1,2,3)] assms(4) by (cases "cont x") auto

end
