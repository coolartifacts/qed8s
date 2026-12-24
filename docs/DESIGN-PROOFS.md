# The qed8s control plane is proven: what that means, in plain words

Status: 23 December 2026. This document explains, without formulas, what has been proven about the design of the qed8s control plane, how it was proven, and what the proofs found. The exact statements and theorem names are in [DESIGN-PROOFS-FORMAL.md](DESIGN-PROOFS-FORMAL.md). The proofs themselves are in [`proofs/`](../proofs) and are checked by the Isabelle proof assistant.

## 1. What was proven

The control plane decides what runs on the cluster. It is made of the API front end, the log of all decisions, the controllers, the placement checker and the node agents. It is proven to keep these promises:

| Promise | Statement |
|---|---|
| Each signed action is used at most once, however often the network replays it | O1 |
| A deleted object never comes back | O1 |
| Only an object's owner can change or delete it | O1 |
| A Deployment never has more instances of its current version than it declares | O3 |
| A node is never given more pods than its capacity | O4 |
| A pod starts only if the log wanted it at that moment; once a delete or an update is committed, the old pod is never started again | O5, rule 8 |
| An exec, log or debug request reaches a pod only if its owner signed it and it was logged first, and it is delivered at most once, on any node | P6, O6 |
| A pod uses another owner's network or volume only while an approval signed by that owner is live; a withdrawn approval never counts again | O9 |
| Once a pod's delete or update is committed, or its instance is retired, the old pod is never connected to a network or volume again | O9, rule 8 |
| Every pod in a pod group's VM belongs to the group's owner, is on the member list in the log, and was wanted when it came in | O13 |
| A group's VM gets a network or volume only with an approval for the whole group; this also holds for pods that join later | O13, O9 |
| Once a change or delete of the group, or of any member, is committed, nothing new happens in the old VM: no start, no new pod, no new connection | O13, rule 8 |
| A group never has more members than its owner signed, and at most one active VM per version | O13, O3 |
| An approval counts only for the owner it names, and a pod gets only the network of the owner it names | O9 |
| A pod starts at most once, on any machine, however often machines reboot and forget | O5 |
| Once a machine's approval is withdrawn, it gets nothing new: no pod, no start, no connection, no keys | O10, rule 8 |
| A volume is used on one machine at a time, and only that machine can record a new state of it | P5f |
| A pod of a group runs only in the group's VM | O13 |
| A machine gets cluster keys only while the cluster owner approves it | O10 |
| Only the cluster owner admits owner keys, each key once; the cluster owner's own key owns nothing but these admissions and machine approvals | O11 |

These promises hold for **any number** of owners, pods, Deployments, networks, nodes and machines. The proofs do not test examples: they cover every possible case.

## 2. How it was proven

![How the design proof is built](images/proof-map.svg)

**One model of the whole cluster.** The proof starts from an exact description of the cluster's rules, taken from the specification (`SPEC.md` sections 5 and 7). In this model:
- **The log** is a list of entries. An entry is added only if the proven components accept it in the state at that point of the log. The entries are: a signed owner action, a new pod instance, a placement, the end of an instance, a start, a connection, a machine admission, and the state and release of a volume.
- **Everything untrusted may do anything:** the network may resend any signed action at any time; the scheduler may place pods anywhere; node VMs may kill pods; machines may reboot and lose their memory; other owners may act as they like. The proofs cover every order of these events.
- **The node agents** act only on entries already in the log: they start pods, deliver requests, connect pods to networks, and give keys to machines.

**Nine facts that always hold.** The heart of the proof is nine *invariants*: facts that hold at the start and that no single step can break. Therefore they hold forever. For example: "every approval to use a network is owned by the owner of that network". Each promise above follows from one or more of these facts.

**What the proof relies on.** Signatures cannot be forged, and the log is one single sequence that every replica agrees on. These are proven, or still to be proven, by the layers below (the crypto component and the replicated log).

## 3. How to read a promise: positions in the log

![Log positions and node events](images/log-positions.svg)

Every promise about a node is stated against a **position in the log**. A pod p starts on node n only after an entry "Started p on n" has been committed at some position k. That entry was accepted only because, in the state at position k, the pod was placed on n, not retired, and made from the current version of a live object.

A delete committed at a later position j comes after the start in the log's order. It can only stop the running pod; it cannot be overtaken by a start. This is decision D9, found with qedsweeper earlier today and now proven for any size:

![The race closed by decision D9](images/race-start.svg)

## 4. What the proof found

Writing the proof required two rules that the specification did not state. Without them, the proof fails, and Isabelle confirmed three concrete attacks on the text as it stood. The first three findings are fixed in the specification by decision D10, the later ones by decisions D13 to D19. Each attack is a short valid log, checked line by line.

### Finding 1: an update could change what an object is

The specification said that an update must keep the owner key, but not that it must keep the kind of object. So owner A could create a pod and then "update" it into an approval for owner B's network. B never signed anything, yet A's pod was joined to B's network.

![An update that changes the kind of an object](images/kind-change.svg)

The same trick lets an owner turn a pod into an **owner admission** for a new key, admitting someone the cluster owner never admitted (see the next drawing, bottom).

**Fixed (decision D10):** an update keeps the kind of the object. A pod stays a pod.

### Finding 2: the cluster owner could admit its own key

The specification claimed that the cluster owner's key is never admitted as an owner key, but no rule prevented it. With that admission, the cluster owner could own pods and enter them. This breaks the design rule that the cluster owner has no access to pods.

![Attacks on owner admission](images/admission-attacks.svg)

**Fixed (decision D10):** an owner admission may not name the cluster owner's key.

### Finding 3: admitting a machine was still check-then-act

The design rules list machine admission among the actions that must be conditional log entries, like starts and connections. The specification still let the check read the log first and give the keys later. That leaves the same race that D9 closed for starts and connections: a withdrawal committed during the check would not stop the admission.

**Fixed (decision D10):** admission is now a conditional log entry "Admitted(machine, session)", and keys are given only after it is committed. The proof of O10 uses this form.

### Finding 4 (20 December 2026): a deleted pod could be connected again

The specification said that a pod is not connected again after its own deletion. But the rule for a connection looked only at the network and the approval, not at the pod. A deleted pod that was still running could be connected again to a network it had been allowed to use. The proof of O9 did not show this, because its statement said nothing about the pod. The gap was found by comparing the statement with the text, and Isabelle then confirmed the attack.

**Fixed (decision D13):** a connection is accepted only if the pod is still wanted on its node, the same condition as for a start. With this rule, the promise is proven for any size.

### Finding 5 (20 December 2026): three rules missing around pod groups

- **Too many members.** The owner of a pod group signs the largest number of members, but no rule checked it. Pods joining a running group could exceed it.
- **Two VMs for one group.** Nothing limited the number of VMs of one group, so its pods could run twice.
- **A second start from an old entry.** O5 asked for an earlier start entry in the log, but not that each entry is used only once. A node agent that started a killed pod again, after its deletion, would still have satisfied it.

**Fixed (decision D14):** the log checks the number of members, allows one active VM per version of a group, and an instance is started at most once. All three are proven for any size.

### Finding 6 (23 December 2026): five gaps found by writing the code

A first implementation, which is not published yet, showed five gaps that the proofs had not. Isabelle confirms an attack for each:

- **An approval for a pod that does not exist yet.** Approvals named only an object ID, and owners choose IDs. B approves A's pod 30; before A creates it, C creates an object with ID 30 and gets B's network. In the same way C could offer A a network under the ID that A's pod asks for.
- **A withdrawn machine.** A pod placed on a machine before its approval was withdrawn could still be started there afterwards.
- **A second start after a reboot.** A machine that reboots forgets which pods it had started, and could start one again from its old entry in the log. The earlier proof of "starts at most once" did not show this, because in its model machines never rebooted.
- **A pod of a group in a VM of its own,** next to the group's VM.
- **A volume on two machines at once.**

**Fixed (decisions D15 to D19):** references name the owner's key; a start needs the machine's live approval; entries count only for the boot they name; a pod of a group gets no VM of its own; a volume has one holder. All five are proven for any size, and one more log shows that a volume can still move to another machine when its holder reboots.

## 5. One node: pods kept apart, also when they come and go

Status: 19 December 2026. A second proof covers one node (layer L2 in `SPEC.md` section 8.3): the promises P1 to P4, that pods on one machine are kept apart.

**The model.** A node with memory frames, devices that do DMA through the SMMU, pods, the node VM, and the proven components (VM manager and node agent). The proven components give frames, channels and devices to pods and take them back, at any time and in any order. Pods and the node VM run any code at all: whatever they write may depend on everything they can see. Their devices can write wherever the SMMU lets them.

**What is proven, for any number of pods, frames and devices:**
- **Nothing leaks between owners.** Take any run of the node and remove everything that pods of other owners did. A pod sees exactly the same as before: the same memory, the same virtual CPU, the same devices. So nothing another owner's pod does, directly or by DMA, reaches it, even though pods, channels and devices change all the time. This is the confidentiality theorem that seL4's own proof cannot give for qed8s (`platform-coverage.md`, G5).
- **A pod changes only what it holds.**
- **The VM manager keeps its rules:** a frame is held by one pod or shared on an allowed channel, never both; kernel memory is never given out; a freed frame holds zeros; a device reaches only memory of its own pod, and an unassigned device reaches nothing.

The proof shows why the wiping and the SMMU rules are needed: without them, a frame or a device would carry data from one pod to the next.

**What is still open here.** This proves the design of the node, not seL4 itself. It still has to be shown that seL4, extended to the SMMU, and the VM manager really behave like this model. That is the largest proof work left. Interrupts and timing are not in this model.

## 6. What is not covered yet

- **The parts below:** the crypto component and the replicated log are taken as given (O2, O7, P5).
- **Liveness:** that the cluster eventually does what owners asked (O3, liveness part).
- **The VM manager's part of a start:** that a started pod gets exactly the memory and devices in its spec. Section 5 proves the node's rules on a model; the link between that model and the control plane's "start" is not proven yet.
- **Scheduling constraints other than capacity:** not modelled yet.
- **Faithfulness:** the model is written by hand from the specification, so its match with the text is checked by people. The code will later have to be proven against the model's rules.

## 7. Re-running the proofs

```
isabelle build -D proofs
```

This takes a bit more than one minute with Isabelle2026. The files are `Cluster.thy` (the model), `Theorems.thy` (the proofs), `PodGroups.thy` (pod groups), `Sessions.thy` (reboots, withdrawn machines and volumes), `Attacks.thy` (the attacks on earlier texts) and `Node.thy` (one node, section 5). None of them contains an unfinished proof.

To redraw the pictures: `python docs/images/draw_design_proofs.py`.
