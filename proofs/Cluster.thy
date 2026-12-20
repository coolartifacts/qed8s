(* The qed8s control plane, as specified in docs/SPEC.md sections 5.1 to 5.3.

   One state machine for the whole cluster, for any number of owners, objects, instances,
   nodes and machines (all identifiers are natural numbers, without bound).

   - The log is a list of entries. An entry is appended only if the proven components that
     write it (API front end, controllers, placement checker, node agents) accept it in the
     state at its position: apply returns None for a refused entry.
   - Signatures are unforgeable and the log is linearizable (hypotheses from lower layers):
     an Owner entry carries the key whose valid signature it has.
   - Everything else (network, scheduler, node VMs, other owners) is untrusted: it may propose
     any entry at any time, in any order, as often as it likes.

   Three rules are switches, so that the text of the specification before decisions D10 and D13
   and after them can all be stated: keep_kind (an update keeps the object's kind), no_kc_admit
   (the cluster owner's key is never admitted as an owner key) and connect_wanted (a pod is
   connected only while it is still wanted on its node).

   Pod groups (D12): a group instance is an instance like any other, whose source is a PodGroup,
   and which also has a list of members. So placement, capacity, start, connection and exec
   follow the same rules for pods and for groups. A member is a Pod or Deployment that names
   the group; a Deployment is one member, whatever its number of replicas. *)

theory Cluster
  imports Main
begin

type_synonym key = nat
type_synonym oid = nat
type_synonym aid = nat
type_synonym iid = nat
type_synonym node = nat
type_synonym hw = nat

record spec =
  res :: nat          \<comment> \<open>resources the pod needs\<close>
  uses :: "oid set"   \<comment> \<open>networks and volumes the pod declares\<close>
  ingroup :: "oid option"  \<comment> \<open>the PodGroup the pod names, if any (D12)\<close>

datatype content =
    CPod spec
  | CDeploy spec nat  \<comment> \<open>pod template and number of replicas\<close>
  | CNet
  | CVol
  | CUse oid oid      \<comment> \<open>UseApproval: resource, target (Pod or Deployment)\<close>
  | CNode hw          \<comment> \<open>NodeApproval for a hardware key\<close>
  | COwner key        \<comment> \<open>OwnerAdmission of an owner key\<close>
  | CGroup spec nat   \<comment> \<open>PodGroup: resources, networks and volumes; most members\<close>

fun kind :: "content \<Rightarrow> nat" where
  "kind (CPod _) = 0" | "kind (CDeploy _ _) = 1" | "kind CNet = 2" | "kind CVol = 3"
| "kind (CUse _ _) = 4" | "kind (CNode _) = 5" | "kind (COwner _) = 6"
| "kind (CGroup _ _) = 7"

fun is_res :: "content \<Rightarrow> bool" where
  "is_res CNet = True" | "is_res CVol = True" | "is_res _ = False"

fun is_appr :: "content \<Rightarrow> bool" where
  "is_appr (CUse _ _) = True" | "is_appr (CNode _) = True" | "is_appr (COwner _) = True"
| "is_appr _ = False"

fun spec_of :: "content \<Rightarrow> spec option" where
  "spec_of (CPod s) = Some s" | "spec_of (CDeploy s _) = Some s"
| "spec_of (CGroup s _) = Some s" | "spec_of _ = None"

fun limit :: "content \<Rightarrow> nat" where
  "limit (CPod _) = 1" | "limit (CDeploy _ m) = m" | "limit (CGroup _ _) = 1"
| "limit _ = 0"

fun is_group :: "content \<Rightarrow> bool" where
  "is_group (CGroup _ _) = True" | "is_group _ = False"

fun max_members :: "content \<Rightarrow> nat" where
  "max_members (CGroup _ m) = m" | "max_members _ = 0"

text \<open>The group that a Pod or Deployment names.\<close>
fun group_of :: "content \<Rightarrow> oid option" where
  "group_of (CPod s) = ingroup s" | "group_of (CDeploy s _) = ingroup s" | "group_of _ = None"

record object =
  okey :: key
  ver :: nat
  live :: bool
  cont :: content

datatype op = Create key content | Update content | Delete | Exec iid

record action =
  aop :: op
  aobj :: oid
  aver :: nat
  aid :: aid

datatype entry =
    Owner action key            \<comment> \<open>an owner action with a valid signature by this key\<close>
  | Instance iid oid            \<comment> \<open>controller: a new instance from a Pod or Deployment\<close>
  | GroupInstance iid oid "(oid \<times> nat) list"
      \<comment> \<open>controller: a new instance of a PodGroup, with its members and their versions (D12)\<close>
  | Member oid iid node         \<comment> \<open>node agent: a pod joins a group instance (D12)\<close>
  | Place iid node              \<comment> \<open>placement checker\<close>
  | Retire iid                  \<comment> \<open>controller ends an instance\<close>
  | Started iid node            \<comment> \<open>node agent, conditional (D9)\<close>
  | Connected iid oid node      \<comment> \<open>node agent, conditional (D9, D13)\<close>
  | Admitted hw                 \<comment> \<open>node admission, conditional (D10)\<close>

record state =
  obj :: "oid \<Rightarrow> object option"
  used :: "aid set"
  admits :: "key set"           \<comment> \<open>every key ever named by an OwnerAdmission\<close>
  execs :: "(aid \<times> iid) set"   \<comment> \<open>accepted exec, logs and debug requests\<close>
  inst :: "iid \<Rightarrow> (oid \<times> nat \<times> spec) option"  \<comment> \<open>source, its version, spec\<close>
  retired :: "iid set"
  placed :: "iid \<Rightarrow> node option"
  started :: "iid \<Rightarrow> node option"
  membs :: "iid \<Rightarrow> oid \<Rightarrow> nat option"  \<comment> \<open>members of a group instance, with versions\<close>
  conn :: "iid \<Rightarrow> oid set"     \<comment> \<open>networks and volumes with a Connected entry\<close>

record params =
  kc :: key                     \<comment> \<open>the cluster owner's key\<close>
  cap :: "node \<Rightarrow> nat"
  hwk :: "node \<Rightarrow> hw"
  keep_kind :: bool
  no_kc_admit :: bool
  connect_wanted :: bool        \<comment> \<open>D13\<close>

definition init :: state where
  "init = \<lparr>obj = Map.empty, used = {}, admits = {}, execs = {}, inst = Map.empty,
           retired = {}, placed = Map.empty, started = Map.empty,
           membs = (\<lambda>_. Map.empty), conn = (\<lambda>_. {})\<rparr>"

definition admitted :: "state \<Rightarrow> key \<Rightarrow> bool" where
  "admitted S k \<longleftrightarrow> (\<exists>u x. obj S u = Some x \<and> live x \<and> cont x = COwner k)"

definition node_ok :: "state \<Rightarrow> hw \<Rightarrow> bool" where
  "node_ok S h \<longleftrightarrow> (\<exists>u x. obj S u = Some x \<and> live x \<and> cont x = CNode h)"

definition active :: "state \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> iid set" where
  "active S s v = {p. \<exists>sp. inst S p = Some (s, v, sp) \<and> p \<notin> retired S}"

definition resq :: "state \<Rightarrow> iid \<Rightarrow> nat" where
  "resq S q = (case inst S q of Some (_, _, sp) \<Rightarrow> res sp | None \<Rightarrow> 0)"

definition load :: "state \<Rightarrow> node \<Rightarrow> nat" where
  "load S n = (\<Sum>q \<in> {q. placed S q = Some n \<and> q \<notin> retired S}. resq S q)"

text \<open>Object m is live and at version w.\<close>
definition current :: "state \<Rightarrow> oid \<Rightarrow> nat \<Rightarrow> bool" where
  "current S m w \<longleftrightarrow> (\<exists>y. obj S m = Some y \<and> live y \<and> ver y = w)"

text \<open>Object m is a Pod or Deployment that names s as its group.\<close>
definition names :: "state \<Rightarrow> oid \<Rightarrow> oid \<Rightarrow> bool" where
  "names S m s \<longleftrightarrow> (\<exists>y. obj S m = Some y \<and> group_of (cont y) = Some s)"

text \<open>Both desired and desiredGroup of SPEC 5.3: for a group instance, every member must be
  current too. An instance of a single pod has no members.\<close>
definition desired :: "state \<Rightarrow> node \<Rightarrow> iid \<Rightarrow> bool" where
  "desired S n p \<longleftrightarrow> (\<exists>s v sp x. inst S p = Some (s, v, sp) \<and> p \<notin> retired S \<and>
     placed S p = Some n \<and> obj S s = Some x \<and> live x \<and> ver x = v) \<and>
     (\<forall>m w. membs S p m = Some w \<longrightarrow> current S m w)"

definition joined :: "state \<Rightarrow> iid \<Rightarrow> oid \<Rightarrow> bool" where
  "joined S p r \<longleftrightarrow> (\<exists>s v sp x y. inst S p = Some (s, v, sp) \<and> obj S s = Some x \<and>
     obj S r = Some y \<and> live y \<and> is_res (cont y) \<and> r \<in> uses sp \<and>
     (okey x = okey y \<or> (\<exists>u z. obj S u = Some z \<and> live z \<and> cont z = CUse r s)))"

text \<open>SPEC 5.2, the create row: who may sign, and what must already hold.\<close>
definition create_ok :: "params \<Rightarrow> state \<Rightarrow> key \<Rightarrow> content \<Rightarrow> bool" where
  "create_ok P S k c \<longleftrightarrow> (case c of
      CUse r t \<Rightarrow> (\<exists>y. obj S r = Some y \<and> live y \<and> is_res (cont y) \<and> okey y = k) \<and> admitted S k
    | CNode h \<Rightarrow> k = kc P
    | COwner k' \<Rightarrow> k = kc P \<and> k' \<notin> admits S \<and> (no_kc_admit P \<longrightarrow> k' \<noteq> kc P)
    | _ \<Rightarrow> admitted S k) \<and>
    (\<forall>s. group_of c = Some s \<longrightarrow>
       (\<exists>x. obj S s = Some x \<and> live x \<and> is_group (cont x) \<and> okey x = k))"

definition mark :: "state \<Rightarrow> action \<Rightarrow> state" where
  "mark S a = S\<lparr>used := insert (aid a) (used S)\<rparr>"

definition create_step :: "params \<Rightarrow> state \<Rightarrow> action \<Rightarrow> key \<Rightarrow> key \<Rightarrow> content \<Rightarrow> state option" where
  "create_step P S a k k' c = (if obj S (aobj a) = None \<and> k = k' \<and> create_ok P S k c
     then Some ((mark S a)\<lparr>obj := (obj S)(aobj a \<mapsto> \<lparr>okey = k, ver = 0, live = True, cont = c\<rparr>),
                admits := (case c of COwner k'' \<Rightarrow> insert k'' (admits S) | _ \<Rightarrow> admits S)\<rparr>)
     else None)"

definition update_step :: "params \<Rightarrow> state \<Rightarrow> action \<Rightarrow> key \<Rightarrow> content \<Rightarrow> state option" where
  "update_step P S a k c = (case obj S (aobj a) of None \<Rightarrow> None | Some x \<Rightarrow>
     if live x \<and> aver a = ver x \<and> k = okey x \<and> admitted S k \<and> \<not> is_appr (cont x)
        \<and> (keep_kind P \<longrightarrow> kind c = kind (cont x)) \<and> group_of c = group_of (cont x)
     then Some ((mark S a)\<lparr>obj := (obj S)(aobj a \<mapsto> x\<lparr>ver := Suc (ver x), cont := c\<rparr>)\<rparr>)
     else None)"

definition delete_step :: "state \<Rightarrow> action \<Rightarrow> key \<Rightarrow> state option" where
  "delete_step S a k = (case obj S (aobj a) of None \<Rightarrow> None | Some x \<Rightarrow>
     if live x \<and> aver a = ver x \<and> k = okey x
     then Some ((mark S a)\<lparr>obj := (obj S)(aobj a \<mapsto> x\<lparr>live := False\<rparr>)\<rparr>) else None)"

definition exec_step :: "state \<Rightarrow> action \<Rightarrow> key \<Rightarrow> iid \<Rightarrow> state option" where
  "exec_step S a k p = (case inst S p of None \<Rightarrow> None | Some (s, _, _) \<Rightarrow>
     (case obj S s of None \<Rightarrow> None | Some x \<Rightarrow>
      if live x \<and> k = okey x then Some ((mark S a)\<lparr>execs := insert (aid a, p) (execs S)\<rparr>)
      else None))"

text \<open>SPEC 5.2: an owner action is accepted only with an unused action ID.\<close>
definition owner_step :: "params \<Rightarrow> state \<Rightarrow> action \<Rightarrow> key \<Rightarrow> state option" where
  "owner_step P S a k = (if aid a \<in> used S then None else
     case aop a of
       Create k' c \<Rightarrow> create_step P S a k k' c
     | Update c \<Rightarrow> update_step P S a k c
     | Delete \<Rightarrow> delete_step S a k
     | Exec p \<Rightarrow> exec_step S a k p)"

fun accept_entry :: "params \<Rightarrow> state \<Rightarrow> entry \<Rightarrow> state option" where
  "accept_entry P S (Owner a k) = owner_step P S a k"
| "accept_entry P S (Instance p s) = (case (inst S p, obj S s) of
      (None, Some x) \<Rightarrow> (case spec_of (cont x) of None \<Rightarrow> None | Some sp \<Rightarrow>
         if live x \<and> \<not> is_group (cont x) \<and> card (active S s (ver x)) < limit (cont x)
         then Some (S\<lparr>inst := (inst S)(p \<mapsto> (s, ver x, sp))\<rparr>) else None)
    | _ \<Rightarrow> None)"
| "accept_entry P S (GroupInstance g s M) = (case (inst S g, obj S s) of
      (None, Some x) \<Rightarrow> (case spec_of (cont x) of None \<Rightarrow> None | Some sp \<Rightarrow>
         if live x \<and> is_group (cont x) \<and> card (active S s (ver x)) < limit (cont x) \<and>
            distinct (map fst M) \<and> length M \<le> max_members (cont x) \<and>
            (\<forall>(m, w) \<in> set M. current S m w \<and> names S m s)
         then Some (S\<lparr>inst := (inst S)(g \<mapsto> (s, ver x, sp)), membs := (membs S)(g := map_of M)\<rparr>)
         else None)
    | _ \<Rightarrow> None)"
| "accept_entry P S (Member m g n) = (case (inst S g, obj S m) of
      (Some (s, _, _), Some y) \<Rightarrow>
         if desired S n g \<and> live y \<and> names S m s \<and> membs S g m = None \<and>
            (\<forall>x. obj S s = Some x \<longrightarrow> card (dom (membs S g)) < max_members (cont x)) \<and>
            (\<forall>r \<in> conn S g. joined S g r)
         then Some (S\<lparr>membs := (membs S)(g := (membs S g)(m \<mapsto> ver y))\<rparr>) else None
    | _ \<Rightarrow> None)"
| "accept_entry P S (Place p n) = (case inst S p of None \<Rightarrow> None | Some (_, _, sp) \<Rightarrow>
      if p \<notin> retired S \<and> placed S p = None \<and> node_ok S (hwk P n) \<and> load S n + res sp \<le> cap P n
      then Some (S\<lparr>placed := (placed S)(p \<mapsto> n)\<rparr>) else None)"
| "accept_entry P S (Retire p) = (if p \<in> dom (inst S) \<and> p \<notin> retired S
      then Some (S\<lparr>retired := insert p (retired S)\<rparr>) else None)"
| "accept_entry P S (Started p n) = (if desired S n p \<and> started S p = None
      then Some (S\<lparr>started := (started S)(p \<mapsto> n)\<rparr>) else None)"
| "accept_entry P S (Connected p r n) =
      (if joined S p r \<and> (connect_wanted P \<longrightarrow> desired S n p)
       then Some (S\<lparr>conn := (conn S)(p := insert r (conn S p))\<rparr>) else None)"
| "accept_entry P S (Admitted h) = (if node_ok S h then Some S else None)"

text \<open>Valid logs: every entry accepted in the state at its position.\<close>
inductive_set logs :: "params \<Rightarrow> (entry list \<times> state) set" for P where
  nil: "([], init) \<in> logs P"
| snoc: "(L, S) \<in> logs P \<Longrightarrow> accept_entry P S e = Some S' \<Longrightarrow> (L @ [e], S') \<in> logs P"

text \<open>The node side. Node agents are proven; the node VM may kill pods at any time.
  Each event is recorded with the length of the log when it happened. An instance is started
  at most once (D9), and each Connected, Admitted and Member entry is acted on at most once.

  alive holds the pods that the platform has put into a group's VM. The guest kernel may end
  any of them at any time; the platform itself can only stop the whole VM (kill).\<close>
datatype event = Start node iid | Deliver node iid aid | Connect node iid oid nat
  | Admit hw nat | Add node iid oid nat

fun is_start :: "iid \<Rightarrow> event \<Rightarrow> bool" where
  "is_start p (Start n q) = (q = p)" | "is_start p _ = False"

record sys =
  log :: "entry list"
  st :: state
  running :: "(node \<times> iid) set"
  alive :: "(node \<times> iid \<times> oid) set"  \<comment> \<open>members running in a group's VM\<close>
  delivered :: "(node \<times> aid) set"
  consumed :: "nat set"         \<comment> \<open>log positions a node agent has acted on\<close>
  evs :: "(event \<times> nat) list"

definition sys0 :: sys where
  "sys0 = \<lparr>log = [], st = init, running = {}, alive = {}, delivered = {}, consumed = {}, evs = []\<rparr>"

inductive_set runs :: "params \<Rightarrow> sys set" for P where
  r0: "sys0 \<in> runs P"
| append: "s \<in> runs P \<Longrightarrow> accept_entry P (st s) e = Some S' \<Longrightarrow>
    s\<lparr>log := log s @ [e], st := S'\<rparr> \<in> runs P"
| start: "s \<in> runs P \<Longrightarrow> started (st s) p = Some n \<Longrightarrow>
    \<forall>x \<in> set (evs s). \<not> is_start p (fst x) \<Longrightarrow>
    s\<lparr>running := insert (n, p) (running s),
      alive := alive s \<union> {(n, p, m) | m. m \<in> dom (membs (st s) p)},
      evs := evs s @ [(Start n p, length (log s))]\<rparr> \<in> runs P"
| kill: "s \<in> runs P \<Longrightarrow> s\<lparr>running := running s - {(n, p)},
      alive := alive s - {(n, p, m) | m. True}\<rparr> \<in> runs P"
| guest_end: "s \<in> runs P \<Longrightarrow> s\<lparr>alive := alive s - {(n, g, m)}\<rparr> \<in> runs P"
| add: "s \<in> runs P \<Longrightarrow> k < length (log s) \<Longrightarrow> log s ! k = Member m g n \<Longrightarrow>
    k \<notin> consumed s \<Longrightarrow> (n, g) \<in> running s \<Longrightarrow>
    s\<lparr>consumed := insert k (consumed s), alive := insert (n, g, m) (alive s),
      evs := evs s @ [(Add n g m k, length (log s))]\<rparr> \<in> runs P"
| deliver: "s \<in> runs P \<Longrightarrow> (n, p) \<in> running s \<Longrightarrow> (r, p) \<in> execs (st s) \<Longrightarrow>
    (n, r) \<notin> delivered s \<Longrightarrow>
    s\<lparr>delivered := insert (n, r) (delivered s),
      evs := evs s @ [(Deliver n p r, length (log s))]\<rparr> \<in> runs P"
| connect: "s \<in> runs P \<Longrightarrow> k < length (log s) \<Longrightarrow> log s ! k = Connected p r n \<Longrightarrow>
    k \<notin> consumed s \<Longrightarrow>
    s\<lparr>consumed := insert k (consumed s), evs := evs s @ [(Connect n p r k, length (log s))]\<rparr> \<in> runs P"
| admit: "s \<in> runs P \<Longrightarrow> k < length (log s) \<Longrightarrow> log s ! k = Admitted h \<Longrightarrow>
    k \<notin> consumed s \<Longrightarrow>
    s\<lparr>consumed := insert k (consumed s), evs := evs s @ [(Admit h k, length (log s))]\<rparr> \<in> runs P"

end
