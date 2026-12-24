# qed8s initial specification

*Draft 0.2, 24 December 2026. Not yet reviewed. Phase 0 deliverable, see `DESIGN.md` section 6.3.*

This document gives first precise versions of P1–P8 and O1–O11, O13. It is written in plain mathematics, so that it can be reviewed before a prover is chosen. The control-plane part (sections 5 and 7: O1, O3 safety, O4, O5, O6, O9, O10, O11, O13, P5f and P6) has since been proven in Isabelle on a model of these rules, for any number of owners, objects and nodes; see `DESIGN-PROOFS.md`. The node statements P1 (integrity and confidentiality), P2, P3 and P4 are proven in Isabelle on an abstract model of one node, with pods, channels and devices that change at runtime, for any number of them (`proofs/Node.thy`, `DESIGN-PROOFS-FORMAL.md` section 8); that seL4 and the VM manager implement that model is not yet proven. The rest is not yet machine-checked.

It covers plain-VM pods on AArch64 with one core per node. Confidential pods (T1–T7, A1–A3) are not included.

## 1. Conventions

- A **state** describes the system at one moment. A **trace** is a sequence of states and events.
- An **invariant** holds in every reachable state. A **trace property** holds for every trace.
- `f : A ⇀ B` is a partial function. `f[x]` is undefined if `x` is not in `dom(f)`.
- `L[0..k)` is the first `k` entries of the log `L`.
- "Only if" statements say what the platform never does. They do not promise that something happens, because availability is not proven.
- Anything marked **[D*n*]** depends on a decision in section 10.

## 2. Domains

A **domain** is a unit of isolation. Each node `n` has these domains:

| Domain | Contains | Trust |
|---|---|---|
| `pod(p)` | One pod instance, or one group instance holding the pods of one owner's PodGroup (D12): workload, guest kernel, in-pod agent and its VMM | Arbitrary behaviour assumed |
| `nodeVM(n)` | Linux, device drivers (including the physical functions of SR-IOV devices, without their configuration rights, P8) | Arbitrary behaviour assumed |
| `nodeVM(n, o)` | One per owner `o` with pods on `n` that use a device without SR-IOV: Linux with the virtio backends for `o`'s pods (**D22**). Counts as `o`'s side in the policy | Arbitrary behaviour assumed |
| `vmm(n)` | VM manager | Proven |
| `agent(n)` | Node agent | Proven |
| `crypto(n)` | Crypto component | Proven |
| `core(n)` | Orchestrator core (control-plane nodes only) | Proven |
| `ext` | Everything outside the nodes: cables, outside networks, owners' machines, attackers | Arbitrary behaviour assumed |

"Arbitrary behaviour" means that the proofs must hold for every possible program in that domain. The scheduler and the key brokers are ordinary pods. The scheduler only gets the additional channel C11.

## 3. Channel model

Information may flow between two domains only through these channels. Every other pair must be isolated.

| # | From → to | Content | Limits |
|---|---|---|---|
| C1 | `pod(p)` ↔ its virtual functions | Network and disk I/O through SR-IOV virtual functions assigned to `p` (D11) | Only functions assigned to `p` (P4), bound only to `p`'s approved networks and volumes (P8), encrypting with their keys (X12) |
| C1v | `pod(p)` ↔ `crypto(n)` | Virtio queues, only for devices without SR-IOV | Only queues belonging to `p` |
| C2 | `crypto(n)` ↔ `nodeVM(n)`, `nodeVM(n, o)` | Protected packets and blocks | Ciphertext, except traffic to outside networks, which the platform does not encrypt. What comes from a pod's virtio queues (C1v) goes only to `nodeVM(n, o)` of the pod's owner `o` (D22) |
| C3 | `nodeVM(n)` ↔ `ext` | Network and disk traffic | None: both sides are untrusted |
| C4 | `core(n)`, `agent(n)` ↔ `crypto(n)` | Control messages, log storage | Leave the node only through C2, protected |
| C5 | `agent(n)` → `vmm(n)` | `create_pod`, `destroy_pod`, `assign_device`, `release_device`, `create_channel` | Only the node agent can call these |
| C6 | `vmm(n)` → `agent(n)` | Results and pod exit status | No pod memory content |
| C7 | `agent(n)` ↔ `pod(p)` | Exec, log and debug requests and session data | Requests satisfy P6; session data is ciphertext |
| C8 | `pod(p)` ↔ `vmm(n)` | `attest(report_data)` and the report | The report concerns only `p` |
| C9 | `vmm(n)` → `pod(p)` | Creation and destruction | Only caused by C5 |
| C10 | `agent(n)` → `crypto(n)` | Which pod joins which network or volume | Satisfies O9 |
| C11 | `pod(p)` ↔ `core(n)`, through `crypto(n)` | Placement proposals from the scheduler, and the data it needs to decide | The scheduler sees resource requests, constraints and node capacity of all pods, but no other manifest content |
| C12 | `nodeVM(n)` → `vmm(n)` | Proposed configuration commands for physical functions | Reach the device only if the checker accepts them (P8) |
| C13 | `crypto(n)` → devices, through `vmm(n)` | Keys for virtual functions and namespaces | Only keys of the networks and volumes the binding table allows the function's pod, taken from the table (P8b) |

**Accepted leaks.** Where pod I/O goes through virtio (C1v), the owner's own node VM `nodeVM(n, o)` can see packet and block sizes, block addresses, timing, and which nodes communicate; no node VM sees this for the pods of another owner (D22). With SR-IOV (D11) no node VM sees any of this; what is still visible is visible on the wire and to the device. Every pod may learn about others through timing and shared resource use, including the shared bandwidth of an SR-IOV device or of a device shared below the owners' node VMs. Pods in the same group instance (D12) are not separated from each other at all: only their guest kernel keeps them apart, and their owner chose this. These are excluded from the claims explicitly, not by omission.

`Policy` is the set of domain pairs connected by C1–C13.

## 4. Node state

```
owner   : Frame ⇀ Domain             who owns each memory frame (undefined = free)
shared  : Frame ⇀ (Domain × Domain)  frames used as a channel between two domains
cpuMap  : Domain → Set(Frame)        frames a domain can access with the CPU
dev     : Device ⇀ Domain            which VM a DMA device is assigned to
dmaMap  : Device → Set(Frame)        frames a device can access through the SMMU
vcpu    : VCpu ⇀ Domain              which domain a virtual CPU belongs to
```

Kernel memory and page tables, including SMMU tables, belong to no domain and must never appear in any `cpuMap` or `dmaMap`.

## 5. Cluster state

### 5.1 Objects and actions

Pods, Deployments, networks, volumes, approvals and other API resources are all **objects**:

```
Object = { kind, ownerKey, version, live, content }
State  = { obj : ObjId ⇀ Object, usedActions : Set(ActionId), placements, execs,
           sessions : NodeId → Seq(Session),            the last one is current (D17)
           holder   : VolumeId ⇀ (NodeId, Session) }    who may use a volume (D19)
```

Deleted objects stay in `obj` with `live = false`, so an object ID is never reused.

**References (D15).** Signed content that names an object which may belong to someone else names its owner key as well: `Ref = { id, ownerKey }`. This holds for the target of a `UseApproval` and for the networks and volumes in a manifest. A reference counts only if the object with this ID has this owner key. Owners choose object IDs, so without the key anyone who learns an ID before the object exists could create an object under it and receive what was meant for the other one.

Three kinds of approval are objects as well:

- `UseApproval { resource, target : Ref }`, where the resource is a network or a volume and the target is a pod, a Deployment or a `PodGroup`. Its owner must be the resource's owner.
- `NodeApproval { hardwareKey }`. Its owner must be the cluster owner.
- `OwnerAdmission { admittedKey }`. Its owner must be the cluster owner, `admittedKey` must never have appeared in an earlier `OwnerAdmission`, live or deleted, and `admittedKey` is not the cluster owner's key (**D10**).

A **pod group** (**D12**) lets one owner run several pods in one VM:

- `PodGroup { resources, networks, volumes, maxMembers }`. A Pod or Deployment may name one PodGroup in its content; its pods then run in the group's VM and declare no networks or volumes of their own: they use the group's. Such a pod never gets a VM of its own (**D18**).

Withdrawing an approval means deleting that object. Approvals cannot be updated, only deleted and replaced.

A signed **action** is:

```
Action = { cluster, op, objId, version, actionId, content }     op ∈ {create, update, delete, exec, logs, debug}
```

### 5.2 When an action is accepted

`accept(S, a, sig)` holds if and only if:

1. `a.cluster` is this cluster and `a.actionId ∉ S.usedActions`.
2. `sig` is a valid signature on all of `a` by the key `k`, where:

| `op` | Key `k` | Further conditions |
|---|---|---|
| `create` | `a.content.ownerKey` | `a.objId ∉ dom(S.obj)`. A Pod or Deployment that names a PodGroup: the group is live and has the same owner key (**D12**). For `UseApproval`, `k` is the key of the resource's owner. For `NodeApproval` and `OwnerAdmission`, `k` is the cluster owner's key. For `UseApproval` and all other objects, a live `OwnerAdmission` names `k` |
| `update` | `S.obj[a.objId].ownerKey` | Object is live; `a.version` is its current version; the kind of the object, the owner key and the PodGroup it names stay the same, and the key is still admitted (**D10**, **D12**) |
| `delete` | `S.obj[a.objId].ownerKey` | Object is live; `a.version` is its current version |
| `exec`, `logs`, `debug` | Owner key of the pod | Pod is live; the action names one pod instance |

### 5.3 The log

The log `L` is a sequence of entries. `state(L)` is the result of applying its entries in order to the empty state. Entries are:

- `Owner(a, sig)`: an accepted owner action;
- `Instance(p, source, spec)`: pod instance `p` is created from a live Pod or Deployment that names no PodGroup (**D18**);
- `GroupInstance(g, group, spec, members)`: group instance `g` (one VM) is created from a live PodGroup; `members` lists pods `(p, version)`, each live, naming the group, at its current version (**D12**). There are at most `maxMembers` members, and at most one active instance of the PodGroup at its current version (**D14**);
- `Place(p, n)`: instance `p` is assigned to node `n`;
- `Retire(p)`: a controller ends an instance;
- `Started(p, n, s)`: the node agent of node `n` starts instance `p` in its boot session `s`. The log accepts this entry only if `s` is the current session of `n` (**D17**), `desired(S, n, p, spec)` holds in the state at its position and no earlier `Started` entry names `p`; otherwise it refuses it. For a group instance `g`, the condition is `desiredGroup(S, n, g)`;
- `Member(p, g, n)`: the node agent of node `n` adds pod `p` to the running group instance `g`. The log accepts this entry only if `g` was started in the current session of `n` (**D17**), `desiredGroup(S, n, g)` holds, `p` is live, names the group and is not yet a member, `g` has fewer than `maxMembers` members (**D14**), and, if `g` is connected to a network or volume `r`, `joined(S, g, r)` still holds; otherwise it refuses it (**D12**);
- `Connected(p, r, n)`: the node agent of node `n` connects instance `p` to network or volume `r`. The log accepts this entry only if `desired(S, n, p, spec)` and `joined(S, p, r)` both hold in the state at its position, where `spec` is the spec `p` was created with; otherwise it refuses it. For a group instance `g`, the first condition is `desiredGroup(S, n, g)` (**D13**). `p` must have been started in the current session of `n` (**D17**), and a volume must not be held by another node or session; the entry makes `(n, s)` its holder (**D19**);
- `Admitted(hw, s)`: machine `hw` is admitted for boot session `s`. The log accepts this entry only if `admitted(S, hw)` holds in the state at its position and no earlier `Admitted` entry names session `s`; otherwise it refuses it (**D10**);
- `Flushed(v, n, s, fingerprint)`: the crypto component of node `n` records the state of volume `v`. Accepted only from the holder, in its current session, on an approved node (**D19**);
- `Detached(v, n, s, stale)`: `(n, s)` stops holding `v`. Accepted only if no active instance is connected to `v`. The holder itself writes it, or, with `stale`, the orchestrator core once that session is over or the node's approval was withdrawn (**D19**).

An entry whose condition does not hold at its position has no effect.

**Who may write which entry.** The crypto component tells the core which node and session a proposal comes from (O7a). `Started`, `Member`, `Connected`, `Flushed` and `Detached` without `stale` are taken only from the node and session they name.

Each start of a pod uses a new instance ID. A restarted pod is therefore a new instance, and an exec request for the old one does not apply to it. An instance ID is started at most once, so a second `Started` entry for it is refused.

Helper definitions on a state `S`:

```
desired(S, n, p, spec)  :=  p was created by an Instance entry with this spec, is not retired,
                            is placed on n, admitted(S, hw of n) holds (D16), and its
                            source object is live and at the version used
joined(S, p, r)         :=  network or volume r is live, p's spec declares r by ID and owner key, and
                            ( p and r have the same owner key, or
                              a live UseApproval names r and p's source object, by ID and owner key )
                            for a group instance g: the PodGroup declares r, and the same with
                            the PodGroup in place of p's source object; an approval naming one
                            member pod is not enough
desiredGroup(S, n, g)   :=  g was created by a GroupInstance entry, is not retired, is placed
                            on n, admitted(S, hw of n) holds (D16), its PodGroup is live
                            at the version used, and every member
                            (p, version) is live at that version
admitted(S, hw)         :=  a live NodeApproval names the hardware key hw
```

A pod is never removed from a running group instance: the platform cannot stop one pod inside a VM, only the whole VM. When the PodGroup or a member is updated or deleted, a controller retires the group instance; its VM is stopped (P2) and a new group instance is created with the current members (**D12**).

A `UseApproval` stays valid when the approved Deployment is updated. The resource's owner approves the other owner's object, not one version of it.

## 6. Node statements

**P1. Kernel separation (seL4).** Let `u` and `v` be different domains.

- *Integrity:* a step of `u` changes only state that `u`'s capabilities allow it to change.
- *Confidentiality:* if two states look the same to `v` and the same step is taken in both, the results look the same to `v`, unless `Policy` allows a flow to `v` in that step.

Integrity is to be derived from seL4's existing integrity proof. Confidentiality **cannot** be taken from seL4's existing theorem, which requires a static system without device or virtual timer interrupts (`platform-coverage.md`, G5). It must be proven for qed8s, on top of seL4's functional correctness and the proofs of the VM manager, node agent and crypto component **[D8]**. The design part is done: on an abstract model of the node (`proofs/Node.thy`), both parts hold for every run, with P2 to P4 as invariants, through Rushby's unwinding conditions for the transitive policy "same owner, or from Ctl". Open is the refinement: that seL4, extended to the SMMU, and the VM manager implement that model.

**P2. Separate resources (VM manager).** Invariants:

```
P2a  f ∈ cpuMap(d)  ⇒  owner[f] = d  ∨  d is one of the two domains in shared[f]
P2b  shared[f] = (u, v)  ⇒  (u, v) is allowed by Policy
P2c  a frame is never both owned privately and shared
P2d  each virtual CPU belongs to at most one domain
```

Consequence: no frame owned by a pod is ever accessible to the node VM or another pod.

Trace property P2e (**D22**): a node VM gets no frame shared with a pod or with `crypto(n)` that carries a pod's virtio I/O, except `nodeVM(n, o)` for the pods of owner `o`; when the pod is destroyed, these mappings are revoked before the frames are used again. Without the revoke, a slot reused by another owner is still written by the old owner's node VM (qedsweeper, dynamic-VM model).

**P3. Wipe before reuse (VM manager + seL4).** For every trace: if a frame leaves domain `u`, it contains only zeros before it is accessible to any other domain or device. A new virtual CPU starts with register values that depend only on the pod's specification.

**P4. DMA confinement (VM manager + seL4 + SMMU).** Invariants for every DMA device `x`, including those of the node VM:

```
P4a  dev[x] = d  ⇒  every f ∈ dmaMap(x) satisfies owner[f] = d  ∨  d is in shared[f]
P4b  dev[x] undefined  ⇒  dmaMap(x) = ∅
```

Trace property P4c: between two assignments of `x` to different domains, the device's mappings are removed, the SMMU's cached translations are invalidated, running transfers have ended, and the device is reset.

P4 is what allows P1 to be used although DMA devices are present.

**P5. Protected I/O (crypto component).** For platform networks and volumes:

- *P5a:* the bytes written to C2 are the output of authenticated encryption. No nonce is used twice with the same key.
- *P5b:* keys and plaintext never reach `nodeVM(n)`. What the node VM sees depends only on the ciphertext and the accepted leaks.
- *P5c:* data passed to a pod was sent by an approved member of the same network, or written earlier to the same volume and block address by a pod connected to that volume. Anything else is dropped.
- *P5d:* a network packet is delivered at most once.
- *P5e:* while a volume is attached, a read of a block returns the data last written to it, or fails. After a restart or a move to another node, the volume's state is no older than the last flush that was confirmed to the pod; otherwise the volume is refused.
- *P5f:* at every position of the log, a volume has at most one holder, and all active instances connected to it run on that node in that session. A former holder can confirm no more flushes. If it was cut off while still running, its pods may read their old data for a while, but nothing they write counts (**D19**).

For P5e, the crypto component keeps a fingerprint of each volume (the root of a hash tree). It confirms a flush to the pod only after the new fingerprint is recorded in the replicated log.

**P6. Owner-signed access (node agent).** For every event `deliver(n, p, r)`, where `r` is an exec, log or debug request:

- `r` is recorded in the log as an accepted owner action naming instance `p`, or naming a member of group instance `p`. Inside a group instance, the untrusted guest decides which member receives it (**D12**);
- no earlier `deliver` event for `r` exists in the trace.

**P7. Honest attestation (VM manager).** For every report `R` signed by the VM manager of node `n` and requested by pod `p`:

```
R = sign(nodeKey, { measure(kernel, image, policy) loaded when p was created,
                    instance ID p, source object, node n, report_data })
```

- The measured bytes are exactly those loaded into `p`'s memory at creation.
- `report_data` is chosen by `p`. A pod puts its public key and the verifier's nonce there, so that a key broker can encrypt secrets to that pod.
- The signing key is usable only by the VM manager, and only after the node booted the expected software.

**P8. Device binding (VM manager, checker for physical functions) [D11].** For every SR-IOV device on node `n`:

```
P8a  vf assigned to p  ⇒  bound(vf) ⊆ { networks and volumes p may use (O9) }
P8b  vf assigned to p  ⇒  keys(vf) ⊆ keys of the networks and volumes p may use, chosen by
     crypto(n) from the binding table of agent(n), never from a proposed command
P8c  the physical function never has a namespace or network of a pod bound to itself
P8d  every configuration command reaches the device only after the checker accepted it
     against the binding table set by agent(n); nodeVM(n) never holds the admin queue
```

Trace property P8e: before a virtual function is assigned to another pod, its bindings and keys are removed and it is reset (function-level reset), in addition to P4c. The node VM computes the commands (it runs the vendor driver); the checker only accepts or refuses each one, so the proven part stays small. P8b is a second line of defence: because the key comes from the table, a binding that wrongly passed the checker gives the pod only data it cannot decrypt (found by the SR-IOV model in qedsweeper: with keys that follow the binding, a wrong binding exposes the other owner's data).

## 7. Orchestrator statements

**O1. One signature, one action (API front end + log).** For every position `i` in `L` with `L[i] = Owner(a, sig)`: `accept(state(L[0..i)), a, sig)` holds.

Consequences, to be proven from O1:

- *O1a:* no action ID appears twice in the log.
- *O1b:* after a delete, no later entry makes that object live again.
- *O1c:* an object changes only through an action signed with its own owner's key.

**O2. One history (log).** If one replica has committed `L₁` and another `L₂`, one is a prefix of the other. Committed entries are never lost while at most `f` of `2f + 1` replicas have failed. A read that starts after an entry was committed returns a state that includes it.

**O3. Controllers.**

- *Safety:* for every entry `Instance(p, source, spec)` at position `i`, and every entry `GroupInstance(g, group, spec, members)` with `group` and the members in place of `source`, `source` is live in `state(L[0..i))`, `spec` is exactly what its current version declares, `p` is new, and the number of active instances stays within the declared limit (one for a PodGroup, **D14**).
- *Liveness:* if from some point on the owner's objects do not change, and the scheduler, nodes and network keep cooperating, the active instances eventually match the declared ones. This is the only liveness statement.

**O4. Placement (placement checker).** For every entry `Place(p, n)` at position `i`: node `n` is admitted, the resources of all instances placed on `n`, including `p`, fit its capacity, and the constraints in `p`'s spec hold. `p` is not already placed.

**O5. Only committed pods (node agent).** For every event `start(n, p, spec)` there is a position `k` such that:

- `L[k] = Started(p, n, s)` was accepted and the event happens in boot session `s` (**D17**), so `desired(state(L[0..k)), n, p, spec)` holds;
- the event happens after `L[k]` is committed, and no other `start` event for `p` exists in the trace, on any node (**D14**);
- the pod receives exactly the resources, volumes, devices and secret references in `spec`, and no undeclared network or channel.

"Exactly the committed pods" in `DESIGN.md` means that no other pod is started. Whether a committed pod does start depends on availability and is not claimed.

Because the check and the entry are one step of the log, no pod starts after the deletion or a change of its source was committed: such an entry before `L[k]` makes `Started` fail, and one after it can only end the running pod (**D9**).

**O6. Logged before use.** Before every `deliver(n, p, r)` event, the entry for `r` is already committed. P6 and O6 share one check in the node agent.

**O7. Protected control plane (crypto component + log).**

- *O7a:* if a proven component on node `m` accepts a message as coming from node `n`, then `n` sent it to `m` in the current session, and `m` has not accepted it before.
- *O7b:* the node VMs and `ext` see only ciphertext and the accepted leaks.
- *O7c:* after a restart, a replica either continues from a state no older than its last confirmed write, or detects the rollback and does not take part until it has caught up. The method is **[D4]**.

**O8. End to end.** Under the assumptions in section 9, every trace of the whole cluster satisfies the five properties in section 8. The proof uses the interface contracts below.

**O9. Use of networks and volumes (API front end + node agent + crypto component).** For every event `connect(n, p, r)`, where `r` is a platform network or a volume, there is a position `k` such that `L[k] = Connected(p, r, n)` was accepted, so `desired(state(L[0..k)), n, p, spec)` (for a group instance, `desiredGroup`) and `joined(state(L[0..k)), p, r)` hold, and the event happens after `L[k]` is committed. The keys of `r` are used for `p`'s data only between `connect` and `disconnect`.

As for starts (O5, D9), the check and the entry are one step of the log, so a pod cannot be connected again after one of these was committed: a withdrawal, the deletion of the resource, the deletion or a change of the pod's source, or the retirement of the instance. Such an entry before `L[k]` makes `Connected` fail: `joined` covers the first two, `desired` the others (**D13**). How quickly a running pod is disconnected is not claimed.

**O10. Node admission (API front end + crypto component + attestation).** Cluster keys, log data or pods are given to machine `hw` in a boot session only if:

- `L[k] = Admitted(hw, s)` was accepted for this session `s`, so `admitted(state(L[0..k)), hw)` holds, and the keys are given only after `L[k]` is committed;
- `hw` has returned a valid attestation for this session, containing the verifier's fresh nonce;
- the measured software is in the set of expected proven builds.

As for starts and connects (D9), the check and the entry are one step of the log, so a withdrawal of the machine's `NodeApproval` committed before `L[k]` makes `Admitted` fail (**D10**).

How the first node is admitted is **[D5]**, and who may change the set of expected builds is **[D6]**.

**O11. Owner admission (API front end + log).** Let `kc` be the cluster owner's key, fixed for the life of the cluster. At every position in `L`:

- *O11a:* an object whose owner key is not `kc` was created only while a live `OwnerAdmission` named its owner key.
- *O11b:* each key appears in at most one `OwnerAdmission`, ever. `kc` itself is never admitted as an owner key.
- *O11c:* an action signed with `kc` changes only objects owned by `kc`. These are only `NodeApproval` and `OwnerAdmission` objects.

O11c follows from O1c and the rules in section 5.2. It means that the cluster owner's key cannot change, delete, connect or enter another owner's pods. It does not yet rule out indirect access through software builds **[D6]**.

**O13. Pod groups (API front end + log + node agent + VM manager) [D12].** For every group instance `g` on node `n`, where "alive in `g`" means running in `g`'s VM:

- *O13a:* when `g` starts or a pod is added to it, every pod alive in `g` is desired as a member in the state at that log position (follows from `Started` and `Member`, as O5);
- *O13b:* every pod alive in `g` has the owner key of `g`'s PodGroup;
- *O13c:* when `g` is connected to `r`, or a pod is added to a connected `g`, every pod alive in `g` is a current member, and `r`'s owner approved the PodGroup or owns `r` (O9 for groups);
- *O13d:* every pod alive in `g` is in `g`'s member list in the log. Removing a pod means stopping the whole VM (P2).

## 8. Composition

### 8.1 Interface contracts

Each interface needs one shared specification. The left side guarantees it and the right side may assume it.

| # | Interface | Guarantee | Given by | Used by |
|---|---|---|---|---|
| I1 | seL4 → all native components | Memory and capabilities are separated; only channels carry information | P1 | P2–P8, O1–O11, O13 |
| I2 | VM manager → seL4 | DMA devices cannot break kernel assumptions | P4 | P1 |
| I3 | VM manager → node agent | A created pod has exactly the requested resources, wiped and unshared | P2, P3 | O5 |
| I4 | Crypto → core and node agent | Messages are authentic, private, and delivered at most once | O7 | O2, O5, O9 |
| I5 | API front end → log | Every owner entry was accepted | O1 | O3, O5, O6, O9 |
| I6 | Log → node agent | Reads include everything committed before the read; a conditional entry such as `Started` is checked and appended in one step | O2, O7 | O5, O6, O9 |
| I7 | Node agent → crypto | Only approved pods are connected | O9 | P5 |
| I8 | Node admission → every node | Every node holding keys runs the proven software | O10 | O2, O7 |

I1 and I2 refer to each other, as do O7 and O10. The proof must therefore go by induction over the trace: each guarantee up to step `i` may be used only to prove the others at step `i + 1`.

### 8.2 Coverage

| Property in `DESIGN.md` section 1 | Statements | Assumptions |
|---|---|---|
| Isolation | P1, P2, P3, P4, O13b | X1–X6; D8 |
| Control over what is started and connected | O1, O3, O5, O6, O9–O11, O13, P6 | X1–X9; D6 |
| Confidentiality of secrets and data | P1–P5, P7, O7, O9, O10, O11 | X1–X9; D6, D8 |
| Consistency of cluster state | O2, O4, O7 | X1–X10; D4 |
| Liveness of the control core | O3 | X1–X10, plus cooperation of the untrusted parts |

### 8.3 Proof layers

The proofs form layers. Each layer exports a small set of statements, its **basis**, and the layer above may use only that basis.

| Layer | Basis it exports | Built from |
|---|---|---|
| L0 Hardware and environment | Model of CPU, memory, SMMU, interrupts and TPM; what lies outside software: secure cryptography, safe keys, how replicas fail; timing excluded | Assumptions X1–X10, the only unproven statements |
| L1 Kernel | Every kernel call does exactly what the kernel specification says; integrity for each call; CPU and SMMU mappings never include kernel memory; for each domain, what it can observe, and that its behaviour depends only on that | L0; seL4's existing proofs, extended to the SMMU |
| L2 Separation | P1–P4: a node is a set of separate domains that interact only through the channels in section 3, including confidentiality and pods created at runtime | L1; VM manager |
| L3 Protected data | P5, P7, O7: private and authentic networks, volumes and node links, for a given table of keys and members; honest attestation | L2; crypto component, VM manager |
| L4 Cluster state | O1–O4, O11: one history that contains only permitted entries | L3; orchestrator core |
| L5 Node control | O5, O6, O9, O10, P6: nodes act only as the history allows | L2–L4; node agent, crypto component, admission |
| L6 End to end | O8: the properties in section 8.2 | L1–L5 |

Rules:

1. **Only the basis is visible.** A proof never uses internal details of a lower layer. A lower layer can then change without affecting the proofs above, as long as its basis stays the same.
2. **Each basis is one abstract model with theorems about it.** The layer's code is proven to refine that model. From L3 upwards, proofs talk about domains and channels, not about page tables.
3. **Each basis is minimal and self-contained.** It contains only what the layers above need, and it defines every term it uses, such as state, pod, channel or key, without referring to anything else. A smaller basis is easier to check and to carry to another tool, and leaves the layer below more freedom to change.
4. **What a domain can observe is proven, not chosen.** Each domain's observation (its projection) is part of the basis of the layer below, derived from what the domain is allowed to access. For a pod, that is the memory mapped in its page tables, its registers and virtual CPU state, and the channels and notifications it holds. The layer below proves that everything the domain does and observes depends only on its projection. A layer above never defines a projection itself, because a projection that leaves something out would make every separation proof built on it worthless without anyone noticing. Timing is the one exception: it is excluded (section 9), and that exclusion is stated, not proven.
5. **Only L0 contains assumptions.** Every assumption of a layer above L0 is a theorem exported by a named layer below it. Only L0 holds statements that are not proven: what lies outside software (hardware behaviour, secure cryptography, keys kept safe, how replicas fail) and the decision to exclude timing. They are listed in section 9, and that list is kept as short as possible. If a proof needs something new, it is first proven in a lower layer; only if that is impossible is it added to section 9, with the reason.
6. **Loops are visible.** Where a lower layer relies on a higher one, the dependency is stated as a parameter and closed in L6 by induction over the trace. There are two: L3 takes the table of keys and members, which L5 fills (O9, O10), and L4 assumes that all replicas run the proven software, which L5 ensures (O10).
7. **Each layer may use its own prover.** Because a layer sees only the basis below it, the tool can be chosen per layer. Where a basis is written down again in another tool, that copy is an assumption, not a proof: it is listed in section 9 and checked by a person, statement by statement. Rule 3 keeps these copies short. L1 and L2 stay in Isabelle/HOL, because seL4's proofs and its large kernel model are there. For L3 to L6, whose bases are small, the choice is open.
8. **The code has no way down except the basis.** Rule 1 limits what a proof may use; this rule limits what the code can do. A component of a layer reaches lower layers only through the operations of the bases its row names under "Built from", never a lower layer directly: for example, the node agent never holds a capability to a pod's memory or to untyped memory, so it cannot get around the VM manager. Otherwise the code could break a boundary of a lower layer while every proof still holds. Two proofs ensure this. (a) The layer's refinement proof gives its code a semantics whose only effects are the basis operations: no raw kernel calls, no unchecked memory access (`unsafe` in Rust), no inline assembly. (b) The layer below exports an invariant: each component of the layer above holds exactly the capabilities and mappings of its interface, and nothing gives it others later. (b) is what makes (a) true of the running system and not only of the source code.

The confidentiality proof of D8 is the main result of L2. All statements about secrets in the layers above depend on it.

## 9. Assumptions

| # | Assumption |
|---|---|
| X1 | The CPU, memory, SMMU and interrupt controller behave as documented |
| X2 | Firmware below seL4 does not interfere, and starts the measured software |
| X3 | seL4's proofs hold for the deployed configuration. Boot code, assembly, and cache and TLB handling are correct |
| X4 | seL4's functional correctness and integrity proofs can be used for a system that changes at runtime. **To confirm with seL4 proof experts.** Confidentiality is no longer assumed, see P1 and D8 |
| X5 | Compilers, linkers and proof checkers are correct |
| X6 | A device reset works as documented, including clearing device memory |
| X7 | The signature, hash and encryption schemes are secure |
| X8 | Owners and the cluster owner keep their signing keys safe; the hardware keeps the node's attestation key safe |
| X9 | Random number generation on the nodes is sound |
| X10 | At most `f` of `2f + 1` log replicas fail at the same time, and they fail by stopping |
| X11 | An SR-IOV device keeps its virtual functions apart: a function reaches only the namespaces and networks bound to it; functions share no state visible to another function or to the physical function, except the bindings and performance; a function-level reset clears all state of the function. Checked for each device model used |
| X12 | Encryption in an SR-IOV device uses exactly the keys loaded for each function and namespace, never reveals them, and meets X7 |

Timing and other side channels are excluded. X10 allows only stopping failures because O10 ensures that every replica runs the proven software.

## 10. Decisions found while writing this

| # | Question | Proposal |
|---|---|---|
| D1 | **Outside networks.** A server on the internet does not know the platform's keys, so P5 cannot hold there | **Decided:** P5 covers only platform networks and volumes. The manifest declares outside networks explicitly, and pods protect that traffic themselves, for example with TLS |
| D2 | **Who may become an owner?** | **Decided:** the cluster owner admits owner keys, but has no access to other owners' pods. Keys are unique and never reissued (O11) |
| D3 | **Rollback of pod volumes.** The node VM could return an old but genuine block of a pod's disk | **Decided:** the crypto component detects and refuses it (P5e). Flushes become slower because they wait for the log; batching them should be tested in Phase 2 |
| D4 | **Rollback of the log after a restart** | A quorum of other replicas, since it needs no special hardware. It does not protect a cluster whose replicas all restart together; a TPM counter would |
| D5 | **First node.** Approvals are stored in the log, but the log needs a node | The cluster owner signs a first configuration with the cluster ID, the first nodes and the expected software. Every owner checks the attestation directly before using the cluster |
| D6 | **Core updates.** How is a new proven build added to the expected set in O10, and an old one removed? | **Open.** The cluster owner alone must not decide this: with a manipulated build on one node, they could read the pods there, which contradicts D2 |
| D7 | **Key management.** The creation, distribution and replacement of network and volume keys is not designed yet | Specify it before building the crypto component in Phase 2 |
| D8 | **Confidentiality between pods.** seL4's theorem does not apply to pods created at runtime | **Decided:** our own proof, stated directly for pods and the channels in section 3. It is the main result of layer L2 (section 8.3). The design proof is done (`proofs/Node.thy`); the refinement from seL4 and the VM manager to it is open |
| D9 | **Start or connect after a delete or withdrawal.** If the node agent reads the log, checks, and starts later, a delete or change committed in between does not stop the start. A model check of the pod life cycle found this race | **Decided:** a start is a conditional log entry `Started(p, n)`, accepted only if the instance is still desired (O5). A model check of reconnects found the same race; since then a connect is a conditional entry `Connected(p, r, n)` as well (O9) |
| D11 | **Pod I/O path.** Through the node VM with virtio, the node VM sees the existence, size and timing of every pod's I/O and can pass it on between owners (shown by the dynamic-VM model in qedsweeper); closing this needs padding, which costs bandwidth and latency | **Decided:** pods use SR-IOV virtual functions for networks and volumes, assigned under P4 and bound under P8. Virtio (C1v) remains only for devices without SR-IOV, served by a node VM per owner (D22). Adds X11 and X12. **Open:** (a) inline disk encryption usually has no authentication, so P5c and rollback detection (D3) for volumes need either authenticated encryption in the device or the crypto component on the volume path; (b) whether seL4 supports MSI through the GICv3 ITS on AArch64; (c) hardware: QEMU emulates SR-IOV for NVMe and an Intel NIC (igb), the ZCU102 has no SR-IOV device; (d) the number of virtual functions limits pods per node |
| D12 | **Pods per node and VM overhead.** One VM per pod costs memory and start-up time, and with SR-IOV every pod needs its own virtual functions, which limits pods per node (D11 d) | **Decided:** an owner may sign a `PodGroup`: its pods run in one VM, with one set of virtual functions. Pods of one group are separated only by their guest kernel, which the owner accepts by signing; between owners nothing changes. Rules (section 5, O13): a pod may name only a group of its own owner; a group instance starts only if the group and every member are desired; networks and volumes are joined by the group, and an approval must name the group; a pod may join a running group instance by a conditional entry `Member`, which checks the approval again; a pod is never removed from a running group instance, the VM is stopped instead; an exec reaches the group instance, not one pod. A model check in qedsweeper (`groups.rs`) proves O13 for these rules, and each rule left out gives an attack: another owner's pod in the group's VM; a deleted member started; a volume reaching a pod its owner did not approve (approval for one pod, or a pod joining after the approval was withdrawn); a removed pod left running by the guest, unknown to the log. Adding pods to a running VM is safe, so scaling up needs no restart |
| D13 | **Connect after the pod's own deletion.** O9 said that a pod is not connected again after its own deletion, but the condition of `Connected` was only `joined`, which looks at the resource and the approval, not at the pod. A deleted or retired instance that was still running could be connected again. Isabelle confirmed a valid log that does this under the rules of D10. The joining model in qedsweeper had the check, so its search did not show the gap | **Decided:** `Connected(p, r, n)` also requires `desired(S, n, p, spec)`, the condition of `Started`, or `desiredGroup(S, n, g)` for a group instance (section 5.3, O9). So an instance of an outdated version cannot reconnect either while it waits to be replaced. Proven in Isabelle for any size (`proofs/`): `no_connect_after_change`, `nothing_after_retire` and O9 with the new condition; `connect_after_own_deletion` is the attack without it. Also proven for group instances (`proofs/PodGroups.thy`) |
| D14 | **Rules found missing by the proof of pod groups.** (a) `maxMembers` was declared but no rule used it, so pods joining a running group instance could exceed the number its owner signed. (b) O3 limits active instances to "the declared limit", but a PodGroup declares none; with two instances of one group, its pods would run twice. (c) O5 asked only for some earlier `Started` entry, so it also held for a node agent that starts a killed instance again from its old entry, after the pod's deletion | **Decided:** (a) `GroupInstance` and `Member` keep the number of members within `maxMembers` (section 5.3); (b) at most one active instance per PodGroup at its current version (section 5.3, O3); (c) an instance has at most one `start` event (O5). Proven in Isabelle for any size (`proofs/`): `group_size`, `one_group_instance`, `start_once` |
| D15 | **References by ID alone.** Owners choose object IDs. B approves A's pod 30 for its network before A has created it, or while the create is on its way; C sees the ID, creates object 30 first and gets the approval. In the same way, C can create the network that A's manifest names, approve A's pod for it, and receive A's traffic. All signatures are valid | **Decided:** every reference to an object that may have another owner contains the owner key (section 5.1). Isabelle: part of `O9` and `O13c`; attacks `approval_taken_by_another`, `network_offered_by_another` |
| D16 | **Starts on a withdrawn machine.** Only `Place` and `Admitted` asked for the machine's approval. A pod placed before the withdrawal could still be started and connected on that machine after it | **Decided:** `desired` requires a live `NodeApproval` of the node. So pods on a withdrawn machine are also retired. Isabelle: `nothing_on_withdrawn_node`; attack `start_on_withdrawn_machine` |
| D17 | **Entries from before a reboot.** After a reboot, a node agent finds a `Started` entry for its node and cannot know whether it already started this pod; starting it breaks "at most one `start` event" (O5, D14). A pod that died in the reboot could also still be connected and hold a volume | **Decided:** `Started`, `Member` and `Connected` name the boot session; the log accepts them only for the current one, and the agent acts only on its own. Pods of an earlier session are retired. Isabelle, with nodes that reboot: `start_once`, `nothing_from_old_session`; attack `second_start_after_reboot` |
| D18 | **A pod of a group in a VM of its own.** The conditions of `Instance` did not exclude a Pod or Deployment that names a PodGroup, so it could run twice: alone and in the group's VM (the Isabelle model allowed this too) | **Decided:** `Instance` requires a source without a PodGroup. Isabelle: `group_pod_never_alone`; attack `group_pod_twice` |
| D19 | **`Volume` entries had no conditions,** so P5e and P5f could not be derived from the log | **Decided:** each volume has at most one holder, a node in a session. `Connected` makes the node the holder, `Flushed` is accepted only from the holder, and `Detached` only when no active instance uses the volume (section 5.3). Isabelle: `P5f`, `flush_by_holder`; attack `volume_on_two_machines` |
| D22 | **Virtio without a shared node VM.** For devices without SR-IOV, a node VM shared by all owners sees the existence, size and timing of every pod's I/O, a channel between owners even with encryption (D11); closing it in a shared node VM needs padding | **Decided (24 December 2026):** each owner with pods on a node that use such a device gets its own node VM `nodeVM(n, o)` for their virtio backends (C2, P2e). Proven in the dynamic-VM model of qedsweeper, without padding, for any number of slots, owners and groups: separation, secrecy and memory structure. Encryption stays required (P5): it keeps the owner's own node VM from reading its pods' data. The node VM must lose a pod's virtio pages when the pod is destroyed. **Decided, the device below:** a driver VM that handles the traffic of several owners is a shared node VM again, even below the owners' node VMs, and opens the same channel (it can drop or delay one owner's traffic depending on another's). So each device without SR-IOV is used in one of two ways: (1) given whole to one owner's `nodeVM(n, o)` (assigned under P4), or (2) shared, driven by the shared `nodeVM(n)`, with the crypto component padding every pod's traffic to it (fixed-size messages on a fixed schedule). Node VMs of different owners and the shared node VM have no channel between them. A small proven multiplexer that would let owners share a device without padding is a later option; it would grow the proven part. **Done:** `proofs/Node.thy` has a node VM per owner and proves that it shares frames only with pods of its own owner (`nodevm_own_group`). **Open:** the cost of one Linux VM per owner and node |
| D10 | **Rules found missing by the design proofs.** (a) The text did not say that an update keeps the kind of an object: an owner could turn its own pod into a `UseApproval` for another owner's network, or into an `OwnerAdmission` for a key of its choice. (b) Nothing stopped the cluster owner from admitting its own key, and then owning and entering pods. (c) Node admission (O10) was still a check followed by a later act, the race that D9 closed for starts and connects. Isabelle confirmed concrete attack logs for (a) and (b) (`proofs/Attacks.thy`) | **Decided:** an update keeps the kind of the object (section 5.2); an `OwnerAdmission` may not name the cluster owner's key (section 5.1); node admission is a conditional log entry `Admitted(hw, s)` (section 5.3, O10). With these rules the control-plane statements are proven (`DESIGN-PROOFS.md`) |

## 11. Next steps

1. Settle D4, D5 and D7. D6 stays open for now, but must be settled before the confidentiality and control claims are complete.
2. Write the abstract models for L1 and L2 (section 8.3) and the exact confidentiality theorem, and confirm X4 with seL4 proof experts.
3. Review every statement against `DESIGN.md`, ideally with someone who did not write them.
4. Model the log, O1, O5 and O9 in TLA+ to find design errors early.
5. Choose the prover, then translate this document.
