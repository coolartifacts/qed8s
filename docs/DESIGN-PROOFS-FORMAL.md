# Design proofs of the qed8s control plane: formal account

Status: 20 December 2026. Scope: the control-plane statements O1, O3 (safety), O4, O5, O6, O9, O10, O11, O13 and P6 of `SPEC.md` section 7. Checked by Isabelle2026; the theories are in [`proofs/`](../proofs).

A plain-language version, with drawings: [DESIGN-PROOFS.md](DESIGN-PROOFS.md).

## 1. What is proven, in one sentence

For every log that the proven components can build, whatever the untrusted parts propose, and for every run of the node agents on such a log, the statements below hold. The number of owners, objects, instances, nodes and machines has no bound.

## 2. The model (`proofs/Cluster.thy`)

### 2.1 Values

All identifiers are natural numbers: keys, object IDs, action IDs, instance IDs, nodes, hardware keys. Nothing depends on their size.

| Isabelle | SPEC 5.1 |
|---|---|
| `object = (okey, ver, live, cont)` | `Object = { kind, ownerKey, version, live, content }`; the kind is the constructor of `cont` |
| `cont`: `CPod spec`, `CDeploy spec n`, `CNet`, `CVol`, `CUse r t`, `CNode hw`, `COwner k`, `CGroup spec m` | Pod, Deployment, network, volume, UseApproval, NodeApproval, OwnerAdmission, PodGroup with at most m members |
| `spec = (res, uses, ingroup)` | the resources a pod or group needs, the networks and volumes it declares, and the PodGroup a pod names |
| `action = (aop, aobj, aver, aid)`, `aop`: `Create k c`, `Update c`, `Delete`, `Exec p` | `Action = { op, objId, version, actionId, content }`; `Exec p` stands for exec, logs and debug |

### 2.2 The log and its state

`state` holds `obj`, `used` (action IDs), `admits` (every key ever named by an OwnerAdmission), `execs` (accepted requests, as pairs of action ID and instance), `inst` (instance ↦ source, version, spec), `retired`, `placed`, `started`, `membs` (group instance ↦ members with versions), `conn` (instance ↦ networks and volumes with a `Connected` entry).

The entries (SPEC 5.3) are `Owner a k`, `Instance p s`, `GroupInstance g s M`, `Member m g n`, `Place p n`, `Retire p`, `Started p n`, `Connected p r n` and `Admitted h`. The last one was added by decision D10 (section 6, F3); in the model it omits the session. `Volume` entries are not modelled.

`accept_entry P S e` returns the next state, or `None` if the entry is refused. It implements:
- `accept` of SPEC 5.2 for owner actions (`owner_step`, `create_ok`);
- the controller rule of O3 for `Instance` and `GroupInstance`;
- the rule of D12 and D14 for `Member`;
- the placement checker rule of O4 for `Place`;
- the conditional entries `Started` (`desired`) and `Connected` (`joined` and, since D13, `desired`), decision D9;
- `Admitted` (`node_ok`).

`logs P` is the set of pairs (L, S) built from `([], init)` by appending entries that `accept_entry` accepts. `S` is `state(L)` of the specification; `take k L` is `L[0..k)`.

### 2.3 The node side

`runs P` adds the node agents to the log:
- **append:** any entry the log accepts, proposed by anyone, at any time;
- **start:** a node agent starts p on n if `started S p = Some n`, at most once per instance (D14); for a group instance, its current members are then alive in the VM;
- **kill:** the node VM stops any pod or group VM at any time;
- **guest_end:** a guest kernel ends any pod of its group at any time;
- **add:** a node agent puts pod m into the running VM of g, for a `Member m g n` entry, at most once per entry;
- **deliver:** a request r is delivered into p on n if p runs on n, `(r, p) ∈ execs S`, and n has not delivered r before;
- **connect / admit:** a node agent acts on a `Connected` or `Admitted` entry at position k of the log, at most once per position.

Each node event is recorded in `evs` with the length of the log at that moment, so "after `L[k]` is committed" means `k < t`.

### 2.4 Hypotheses (from layers below, not proven here)

| ID | Hypothesis | Comes from |
|---|---|---|
| H1 | An `Owner a k` entry carries the key k whose valid signature it has; signatures cannot be forged | crypto component, P5 / O7a |
| H2 | The log is one linearizable sequence; each entry is checked in the state of the entries before it, and checked and appended in one step | O2 and contract I6 |
| H3 | Node agents run the rules of `runs` | the node agent's own proof (code level) |

### 2.5 Three rule switches

`params` has three switches, so that the earlier text of SPEC section 5 and the fixed rules are both instances of the model:
- `keep_kind`: an update keeps the object's kind;
- `no_kc_admit`: the cluster owner's key is never admitted as an owner key;
- `connect_wanted`: a `Connected p r n` entry also requires `desired S n p` (D13).

The theorems assume the switches where stated. `proofs/Attacks.thy` shows that without them the statements fail (section 6).

## 3. Theorems (`proofs/Theorems.thy`)

Notation: `L` is a valid log with state `S`, so `(L, S) ∈ logs P`; `s ∈ runs P` is a run; `(ev, t) ∈ set (evs s)` is a node event at log length `t`.

| SPEC | Theorem | Statement (Isabelle, in words where long) | Switches |
|---|---|---|---|
| O1 | `position` | every position k of a valid log was accepted in the state of `take k L` | none |
| O1a | `O1a` | `i < j < length L`, `L!i = Owner a k`, `L!j = Owner b k'` ⟹ `aid a ≠ aid b` | none |
| O1b | `O1b` | `(step P)** S S'`, `obj S x = Some y`, `¬ live y` ⟹ `obj S' x = Some y` | none |
| O1c | `obj_change` | an entry that changes `obj S x` is an `Owner a k` with `aobj a = x`, and k is the key of x's owner (for a create: the key that becomes its owner) | none |
| O3 safety | `O3_O4` (1), with `accept_entry` for `Instance` | `obj S s = Some x` ⟹ `card (active S s (ver x)) ≤ limit (cont x)`; and each `Instance` entry names a live source at its current version and spec, and a new instance ID | keep_kind |
| O4 | `O3_O4` (2), with `accept_entry` for `Place` | `load S n ≤ cap P n` for every node; each `Place` entry names an admitted node and an unplaced instance | keep_kind |
| O5 | `O5` | `(Start n p, t) ∈ evs` ⟹ ∃k < t. `log s ! k = Started p n` ∧ ∃Sk. `(take k (log s), Sk) ∈ logs P` ∧ `desired Sk n p` | keep_kind |
| Rule 8 (D9) | `no_start_after_change` | if `L!i = Instance p s`, `L!j` updates or deletes s with `i < j`, and `L!k = Started p n`, then `k < j` | none |
| Rule 8 (D13) | `no_connect_after_change` | the same with `L!k = Connected p r n` | connect_wanted |
| Rule 8 | `nothing_after_retire` | if `L!j = Retire p` and `L!k` is `Started p n` or `Connected p r n`, then `k < j` | connect_wanted, only for `Connected` |
| P6, O6 | `P6_O6` | `(Deliver n p r, t) ∈ evs` ⟹ ∃k < t. `log s ! k` is the owner action with ID r, `Exec p`, signed by the key of the owner of p's source, which was live in the state at k; and at most one `Deliver` event exists for r, on any node | keep_kind |
| O9 | `O9` | `(Connect n p r k, t) ∈ evs` ⟹ `k < t`, `log s ! k = Connected p r n`, and in the state at k: r is a live network or volume, p declares it, and either p's source and r have the same owner, or a live `CUse r src` exists **owned by r's owner**; with `connect_wanted`, also `desired Sk n p`; each position is acted on at most once | keep_kind, no_kc_admit |
| O9, rule 8 | `withdrawn_stays_withdrawn` with `O1b` | an approval deleted at position j is not live at any position k > j, so it never again justifies a `Connected` entry | none |
| O10 | `O10` | `(Admit h k, t) ∈ evs` ⟹ `k < t`, `log s ! k = Admitted h`, and in the state at k a live `CNode h` exists, owned by the cluster owner; each position is acted on at most once | keep_kind, no_kc_admit |
| O11a | `create_admitted` | an object whose owner key is not `kc` is created only while `admitted S (okey y)` | none |
| O11b, O11c | `O11` | an `OwnerAdmission` for a key is unique; `¬ admitted S (kc P)`; an object owned by `kc` is a `CNode` or a `COwner` | keep_kind, no_kc_admit |

### 3.1 Invariants used

| Invariant | Content | Lemma |
|---|---|---|
| `inv_struct` | instances point to existing Pods or Deployments at a version they have passed; placements point to instances; starts to placements; each request ID names one instance | `inv_struct_logs` |
| `inv_own` | admissions and node approvals are owned by `kc`; each key admitted once, never `kc`; `kc` owns nothing else; a `CUse r t` is owned by r's owner | `inv_own_logs` |
| `inv_runs` | node events against log positions; delivered requests; positions acted on | `inv_runs_step` |
| `inv_lim`, `inv_cap` | instance counts and node loads | `O3_O4` |
| `inv_grp` | an object that names a group has its owner; members name the group of their instance | `inv_grp_logs` |
| `inv_max` | members of an instance at the current group version ≤ `maxMembers` | `group_size` |

General lemmas about logs: `logs_det` (the state of a log is unique), `logs_prefix`, `ordered` (states at positions are ordered by `step`), `position`.

### 3.2 Pod groups (`proofs/PodGroups.thy`)

A group instance is an instance like any other: its source is the PodGroup, and it has a list of members. So O3, O4, O5, P6/O6 and O9 above hold for group instances as they stand, and `desired` covers `desiredGroup` of SPEC 5.3. `alive s` holds the triples (n, g, m): pod m runs in the VM of g on n.

| SPEC | Theorem | Statement | Switches |
|---|---|---|---|
| O13a | `O13a` | for every `(n, g, m) ∈ alive s` there is a state `Sk` of a prefix of the log with `started Sk g = Some n`, m a member at its current version, and `desired Sk n g` (the group and every member live and current) | keep_kind |
| O13b | `O13b` | every m alive in g names the group of g and has its owner key | keep_kind |
| O13c | `O13c` | if g was connected to r, then for every m alive in g there is a state `Sk` of a prefix of the log in which m is a current member, the instance is desired, r is live and declared by the group, and r's owner owns the group or a live `CUse r grp` **owned by r's owner** exists | all three |
| O13d | `O13d` | every m alive in g is in `membs`, and g runs on n | keep_kind |
| Rule 8 | `no_action_after_group_change`, `no_action_after_member_change`, `no_action_after_group_retire` | after an update or delete of the group or of any member, or a `Retire g`, the log has no `Started`, `Member` or (with `connect_wanted`) `Connected` entry for g | as stated |
| D14 | `group_size`, `one_group_instance`, `start_once` | members ≤ `maxMembers`; at most one active instance at the current version; at most one `Start` event per instance | keep_kind; none for `start_once` |

`wanted_group_runs` (`Attacks.thy`) shows that the rules can be met: a group with one member is started and connected to another owner's network with an approval, and a second pod then joins.

**Modelling choices.**
- A Deployment that names a group is one member, whatever its number of replicas. How many copies the guest runs is not modelled.
- An exec request for a member names the group instance. Which member receives it is up to the guest (P6).
- `Instance` is also accepted for a pod that names a group, because SPEC 5.3 does not forbid it. The theorems hold with it.
- `conn` keeps a network or volume after a disconnect, so `Member` may be refused more often than needed. This affects only availability.
- What the guest kernel does inside the VM is outside every statement: the pods of one group are not separated from each other.

## 4. Attacks on the text before D10 and D13 (`proofs/Attacks.thy`)

`Plit` is the model with all switches off, `Pd10` the one with only `connect_wanted` off, and `Pnow` the one with all on. Each theorem exhibits a concrete valid log.

| Theorem | Log | Breaks |
|---|---|---|
| `kind_change_attack` | B creates network 20; A creates pods 30 and 31; A updates 31 into `CUse 20 30`; `Instance 0 30`; `Connected 0 20 0` is accepted; no object owned by B approves | O9: "both owners signed" |
| `kc_admits_itself` | `kc` creates `COwner kc`, then a pod | O11b, O11c |
| `self_made_admission` | A creates a pod and updates it into `COwner 3`; key 3 creates a network; no admission of key 3 is owned by `kc` | O11a (admission by the cluster owner) |
| `connect_after_own_deletion` (`Pd10`) | B creates network 20 and pod 30; `Instance 0 30`; B deletes 30; `Retire 0`; `Connected 0 20 0` is accepted | O9: "not connected again after its own deletion" |

`wanted_pod_connects` shows that the rules are not too strict: in `Pnow`, a wanted pod is placed, started, connected, and connected again.

Attacks found earlier with qedsweeper on bounded models of the same rules (pod life cycle and joining; `qedsweeper` README, 18 December 2026) show that each of the other rules is needed:
- action IDs used once;
- object IDs never reused;
- owner checks;
- a new instance ID per start;
- delivered requests remembered;
- requests checked against the log;
- the conditional `Started` and `Connected` entries.

## 5. Not covered

- **O2, O7, P5:** these are hypotheses H1 and H2.
- **O3 liveness:** the only liveness statement.
- **O5, third point** ("the pod receives exactly the resources in its spec"): this belongs to the VM manager (P2–P4).
- **O9, last sentence** (keys used only between connect and disconnect): crypto component.
- **Placement constraints other than capacity, and `Volume` entries:** not modelled.
- **Faithfulness:** the model is written by hand from SPEC 5 and 7, and is reviewed, not proven, against them. The code must later be proven against the model's rules.

## 6. Findings, now fixed in the specification (decisions D10, D13 and D14)

- **F1. An update may change an object's kind (SPEC 5.2, `update` row).**
  - The text requires only that the owner key stays the same. An owner can turn its own pod into a UseApproval for another owner's network (O9 broken), or into an OwnerAdmission (O11 broken).
  - Fixed (SPEC 5.2): "the kind of the object and the owner key stay the same".
- **F2. The cluster owner's key may be admitted (SPEC 5.1).**
  - O11b claims that `kc` is never admitted, but no acceptance rule prevents it. The cluster owner could then own pods, against the goal in `DESIGN.md` that the cluster owner has no access to other owners' pods.
  - Fixed (SPEC 5.1): "`admittedKey` is not the cluster owner's key".
- **F3. O10 is still a check-then-act.**
  - The design rule that every start, restart or reconnect is a conditional log entry also lists O10, but SPEC O10 reads the state "at the beginning of the check". This leaves the same race as the start and connect races fixed by D9.
  - Fixed (SPEC 5.3, O10): a conditional entry `Admitted(hw, s)`, accepted only if `admitted(S, hw)` holds at its position, and keys are given only after it is committed. The model and theorem `O10` use this form.

- **F4. A pod could be connected after its own deletion (SPEC 5.3, O9).** Found on 20 December 2026.
  - O9 says that a pod is not connected again after its own deletion, but `Connected` required only `joined`, which reads the resource and the approval. The theorem `O9` was correct and did not mention this case. The qedsweeper model had the check, so the two models differed.
  - Fixed (SPEC 5.3, D13): `Connected` also requires `desired`. Theorems `no_connect_after_change` and `nothing_after_retire`.
- **F5. Three rules missing around pod groups (SPEC 5.3, O3, O5).** Found on 20 December 2026 while modelling D12: `maxMembers` was never checked, no limit on the instances of a group was stated, and O5 did not exclude a second start from the same `Started` entry.
  - Fixed (D14). Theorems `group_size`, `one_group_instance` and `start_once`.

## 8. Node separation, layer L2 (`proofs/Node.thy`)

Status: 19 December 2026. A design proof of P1 (integrity and confidentiality), P2, P3 and P4 on an abstract model of one node, for any number of frames, devices and pods.

**Model.** The node state of SPEC section 4: `owner`, `shared` (frames held privately or as a channel between two domains), `devof`, `dma` (device assignment and SMMU mappings), and the contents `mem`, `devst` (internal device state), `regs` (virtual CPU state). Domains are `Pod n`, `NodeVM` and `Ctl`, which stands for the proven components (VM manager, node agent, crypto component). `acc s d`, the frames `d` reaches with the CPU, is exactly the frames it owns or shares.

- *Steps of domains* (`Write`, `Run`, `Dma`): a pod or the node VM runs arbitrary code. Each step writes a value that is an arbitrary function (`F`, `G`, parameters of the locale) of the domain's whole view. A device does DMA on behalf of its domain, only within `dma`.
- *Steps of Ctl*, the VM manager interface: `Give`, `Take` (wipes the frame and removes it from every SMMU mapping), `Share` (only between domains the policy connects both ways), `Unshare` (wipes, unmaps), `Assign` (resets the device), `Release` (removes all mappings), `MapDma` (only to a frame of the device's domain), `UnmapDma`, `SetRegs`.
- *Views (projections).* A domain sees the contents and holders of the frames it reaches, its virtual CPU, and the state and mappings of its devices. Ctl sees only the control state (`owner`, `shared`, `devof`, `dma`), never memory contents.
- *Policy.* `pol d e` iff `d = e`, or `d = Ctl`, or both are domains other than Ctl in the same group (`grp`, the owner). It is reflexive and transitive, and nothing flows to Ctl.

**Theorems.**

| Theorem | Statement |
|---|---|
| `invariants` | `inv (run as s0)` for every sequence of steps: P2b and P2c (a frame is owned or shared, never both; a channel connects two distinct domains other than Ctl that the policy connects both ways), kernel frames are never reachable, **P3** (a free frame holds zeros), **P4a** (a device reaches only frames of its domain) and **P4b** (an unassigned device has no mappings). P2a holds by the definition of `acc` |
| `integrity` | **P1 integrity:** a step of a domain changes no control state, no memory outside the frames it reaches, no other domain's virtual CPU and no state of other domains' devices |
| `step_consistent`, `local_respect` | Rushby's unwinding conditions: weak step consistency and local respect, for every step |
| `confidentiality` | **P1 confidentiality (D8):** for every sequence `as` and every domain `u ≠ Ctl`, `view (run as s0) u = view (run (purge u as) s0) u`, where `purge u` removes every step that the policy does not let flow to `u`; and Ctl's view is unchanged likewise |
| `owner_separation` | Removing all steps of the domains of other owners, anywhere in a run, changes nothing that a domain of owner `grp u` observes |

The proof of `confidentiality` needs P3 and P4: a frame given to a domain may have been another domain's, and is equal in both runs only because it was wiped; a device's DMA reaches another domain only through a frame both may reach.

**What this closes and what it does not.** It replaces seL4's confidentiality theorem, which requires a fixed policy (G5 reason 1), by one where pods, channels and device assignments change at runtime, and it includes DMA through the SMMU (G1) at the level of the abstract model. Open:
- *The L1 refinement.* That seL4 (with the SMMU) and the VM manager implement this model: every kernel call and VM manager operation is one of these steps, and the views are what the domains can really observe (SPEC 8.3 rule 4). This needs seL4's functional correctness proof extended to the SMMU, and a refinement proof of the VM manager.
- *Interrupts* (G5 reasons 2 and 3) are not in the model. The rule "only interrupts of the running VM" is checked on a small model in qedsweeper, not here.
- *Devices between owners.* A device belongs to one domain here. That an SR-IOV device keeps its virtual functions apart is assumption X11, and approved flows between owners over networks and volumes are layer L3.
- *Timing* is excluded.

## 9. Building

```
isabelle build -D proofs
```

The session `QED8S_Design` (theories `Cluster`, `Theorems`, `PodGroups`, `Attacks`, `Node`, about 3,300 lines) builds in about one minute with Isabelle2026. It contains no `sorry`, and `quick_and_dirty` is not used.

**Trusted:**
- the Isabelle kernel;
- the definitions in `Cluster.thy`, and their match with SPEC sections 5 and 7;
- the definitions in `Node.thy`, and their match with SPEC sections 4 and 6;
- the hypotheses in section 2.4.
