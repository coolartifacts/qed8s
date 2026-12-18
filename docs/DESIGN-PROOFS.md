# The qed8s control plane is proven: what that means, in plain words

Status: 18 December 2026. This document explains, without formulas, what has been proven about the design of the qed8s control plane, how it was proven, and what the proofs found. The exact statements and theorem names are in [DESIGN-PROOFS-FORMAL.md](DESIGN-PROOFS-FORMAL.md). The proofs themselves are in [`proofs/`](../proofs) and are checked by the Isabelle proof assistant.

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
| A machine gets cluster keys only while the cluster owner approves it | O10 |
| Only the cluster owner admits owner keys, each key once; the cluster owner's own key owns nothing but these admissions and machine approvals | O11 |

These promises hold for **any number** of owners, pods, Deployments, networks, nodes and machines. The proofs do not test examples: they cover every possible case.

## 2. How it was proven

![How the design proof is built](images/proof-map.svg)

**One model of the whole cluster.** The proof starts from an exact description of the cluster's rules, taken from the specification (`SPEC.md` sections 5 and 7). In this model:
- **The log** is a list of entries. An entry is added only if the proven components accept it in the state at that point of the log. The entries are: a signed owner action, a new pod instance, a placement, the end of an instance, a start, a connection and a machine admission.
- **Everything untrusted may do anything:** the network may resend any signed action at any time; the scheduler may place pods anywhere; node VMs may kill pods; other owners may act as they like. The proofs cover every order of these events.
- **The node agents** act only on entries already in the log: they start pods, deliver requests, connect pods to networks, and give keys to machines.

**Five facts that always hold.** The heart of the proof is five *invariants*: facts that hold at the start and that no single step can break. Therefore they hold forever. For example: "every approval to use a network is owned by the owner of that network". Each promise above follows from one or more of these facts.

**What the proof relies on.** Signatures cannot be forged, and the log is one single sequence that every replica agrees on. These are proven, or still to be proven, by the layers below (the crypto component and the replicated log).

## 3. How to read a promise: positions in the log

![Log positions and node events](images/log-positions.svg)

Every promise about a node is stated against a **position in the log**. A pod p starts on node n only after an entry "Started p on n" has been committed at some position k. That entry was accepted only because, in the state at position k, the pod was placed on n, not retired, and made from the current version of a live object.

A delete committed at a later position j comes after the start in the log's order. It can only stop the running pod; it cannot be overtaken by a start. This is decision D9, found with qedsweeper earlier today and now proven for any size:

![The race closed by decision D9](images/race-start.svg)

## 4. What the proof found

Writing the proof required two rules that the specification did not state. Without them, the proof fails, and Isabelle confirmed three concrete attacks on the text as it stood. All three findings are now fixed in the specification (decision D10). Each attack is a short valid log, checked line by line.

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

## 5. What is not covered yet

- **The parts below:** the crypto component and the replicated log are taken as given (O2, O7, P5).
- **Liveness:** that the cluster eventually does what owners asked (O3, liveness part).
- **The VM manager's part of a start:** that a started pod gets exactly the memory and devices in its spec (P2 to P4).
- **Scheduling constraints other than capacity, and volume fingerprints:** not modelled yet.
- **Faithfulness:** the model is written by hand from the specification, so its match with the text is checked by people. The code will later have to be proven against the model's rules.

## 6. Re-running the proofs

```
isabelle build -D proofs
```

This takes about 25 seconds with Isabelle2026. The three files are `Cluster.thy` (the model), `Theorems.thy` (the proofs) and `Attacks.thy` (the attacks on the old text). None of them contains an unfinished proof.

To redraw the pictures: `python docs/images/draw_design_proofs.py`.
