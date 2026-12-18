# Design proofs of the qed8s control plane: formal account

Status: 18 December 2026. Scope: the control-plane statements O1, O3 (safety), O4, O5, O6, O9, O10, O11 and P6 of `SPEC.md` section 7. Checked by Isabelle2026; the theories are in [`proofs/`](../proofs).

A plain-language version, with drawings: [DESIGN-PROOFS.md](DESIGN-PROOFS.md).

## 1. What is proven, in one sentence

For every log that the proven components can build, whatever the untrusted parts propose, and for every run of the node agents on such a log, the statements below hold. The number of owners, objects, instances, nodes and machines has no bound.

## 2. The model (`proofs/Cluster.thy`)

### 2.1 Values

All identifiers are natural numbers: keys, object IDs, action IDs, instance IDs, nodes, hardware keys. Nothing depends on their size.

| Isabelle | SPEC 5.1 |
|---|---|
| `object = (okey, ver, live, cont)` | `Object = { kind, ownerKey, version, live, content }`; the kind is the constructor of `cont` |
| `cont`: `CPod spec`, `CDeploy spec n`, `CNet`, `CVol`, `CUse r t`, `CNode hw`, `COwner k` | Pod, Deployment, network, volume, UseApproval, NodeApproval, OwnerAdmission |
| `spec = (res, uses)` | the resources a pod needs and the networks and volumes it declares |
| `action = (aop, aobj, aver, aid)`, `aop`: `Create k c`, `Update c`, `Delete`, `Exec p` | `Action = { op, objId, version, actionId, content }`; `Exec p` stands for exec, logs and debug |

### 2.2 The log and its state

`state` holds `obj`, `used` (action IDs), `admits` (every key ever named by an OwnerAdmission), `execs` (accepted requests, as pairs of action ID and instance), `inst` (instance ↦ source, version, spec), `retired`, `placed`, `started`.

The entries (SPEC 5.3) are `Owner a k`, `Instance p s`, `Place p n`, `Retire p`, `Started p n`, `Connected p r n` and `Admitted h`. The last one was added by decision D10 (section 6, F3); in the model it omits the session. `Volume` entries are not modelled.

`accept_entry P S e` returns the next state, or `None` if the entry is refused. It implements:
- `accept` of SPEC 5.2 for owner actions (`owner_step`, `create_ok`);
- the controller rule of O3 for `Instance`;
- the placement checker rule of O4 for `Place`;
- the conditional entries `Started` (`desired`) and `Connected` (`joined`), decision D9;
- `Admitted` (`node_ok`).

`logs P` is the set of pairs (L, S) built from `([], init)` by appending entries that `accept_entry` accepts. `S` is `state(L)` of the specification; `take k L` is `L[0..k)`.

### 2.3 The node side

`runs P` adds the node agents to the log:
- **append:** any entry the log accepts, proposed by anyone, at any time;
- **start:** a node agent starts p on n if `started S p = Some n`;
- **kill:** the node VM stops any pod at any time;
- **deliver:** a request r is delivered into p on n if p runs on n, `(r, p) ∈ execs S`, and n has not delivered r before;
- **connect / admit:** a node agent acts on a `Connected` or `Admitted` entry at position k of the log, at most once per position.

Each node event is recorded in `evs` with the length of the log at that moment, so "after `L[k]` is committed" means `k < t`.

### 2.4 Hypotheses (from layers below, not proven here)

| ID | Hypothesis | Comes from |
|---|---|---|
| H1 | An `Owner a k` entry carries the key k whose valid signature it has; signatures cannot be forged | crypto component, P5 / O7a |
| H2 | The log is one linearizable sequence; each entry is checked in the state of the entries before it, and checked and appended in one step | O2 and contract I6 |
| H3 | Node agents run the rules of `runs` | the node agent's own proof (code level) |

### 2.5 Two rule switches

`params` has two switches, so that the text of SPEC 5.2 and the fixed rules are both instances of the model:
- `keep_kind`: an update keeps the object's kind;
- `no_kc_admit`: the cluster owner's key is never admitted as an owner key.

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
| P6, O6 | `P6_O6` | `(Deliver n p r, t) ∈ evs` ⟹ ∃k < t. `log s ! k` is the owner action with ID r, `Exec p`, signed by the key of the owner of p's source, which was live in the state at k; and at most one `Deliver` event exists for r, on any node | keep_kind |
| O9 | `O9` | `(Connect n p r k, t) ∈ evs` ⟹ `k < t`, `log s ! k = Connected p r n`, and in the state at k: r is a live network or volume, p declares it, and either p's source and r have the same owner, or a live `CUse r src` exists **owned by r's owner**; each position is acted on at most once | keep_kind, no_kc_admit |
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

General lemmas about logs: `logs_det` (the state of a log is unique), `logs_prefix`, `ordered` (states at positions are ordered by `step`), `position`.

## 4. Attacks on the text before D10 (`proofs/Attacks.thy`)

`Plit` is the model with both switches off. Each theorem exhibits a concrete valid log.

| Theorem | Log | Breaks |
|---|---|---|
| `kind_change_attack` | B creates network 20; A creates pods 30 and 31; A updates 31 into `CUse 20 30`; `Instance 0 30`; `Connected 0 20 0` is accepted; no object owned by B approves | O9: "both owners signed" |
| `kc_admits_itself` | `kc` creates `COwner kc`, then a pod | O11b, O11c |
| `self_made_admission` | A creates a pod and updates it into `COwner 3`; key 3 creates a network; no admission of key 3 is owned by `kc` | O11a (admission by the cluster owner) |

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

## 6. Findings, now fixed in the specification (decision D10)

- **F1. An update may change an object's kind (SPEC 5.2, `update` row).**
  - The text requires only that the owner key stays the same. An owner can turn its own pod into a UseApproval for another owner's network (O9 broken), or into an OwnerAdmission (O11 broken).
  - Fixed (SPEC 5.2): "the kind of the object and the owner key stay the same".
- **F2. The cluster owner's key may be admitted (SPEC 5.1).**
  - O11b claims that `kc` is never admitted, but no acceptance rule prevents it. The cluster owner could then own pods, against the goal in `DESIGN.md` that the cluster owner has no access to other owners' pods.
  - Fixed (SPEC 5.1): "`admittedKey` is not the cluster owner's key".
- **F3. O10 is still a check-then-act.**
  - The design rule that every start, restart or reconnect is a conditional log entry also lists O10, but SPEC O10 reads the state "at the beginning of the check". This leaves the same race as the start and connect races fixed by D9.
  - Fixed (SPEC 5.3, O10): a conditional entry `Admitted(hw, s)`, accepted only if `admitted(S, hw)` holds at its position, and keys are given only after it is committed. The model and theorem `O10` use this form.

## 7. Building

```
isabelle build -D proofs
```

The session `QED8S_Design` (theories `Cluster`, `Theorems`, `Attacks`, about 1,600 lines) builds in about 25 seconds with Isabelle2026. It contains no `sorry`, and `quick_and_dirty` is not used.

**Trusted:**
- the Isabelle kernel;
- the definitions in `Cluster.thy`, and their match with SPEC sections 5 and 7;
- the hypotheses in section 2.4.
