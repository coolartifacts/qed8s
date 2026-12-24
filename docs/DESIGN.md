# Provable Kubernetes Platform: Architecture and Project Scope

*Design note, 16 December 2026*

Related documents: `platform-coverage.md` (which seL4 proofs cover the platform, and the gaps) and `SPEC.md` (initial specification of P1–P8 and O1–O11, O13).

**Platform decisions (16 December 2026):** the first platform is 64-bit Arm (AArch64) with one core per node. DMA confinement will be proven by extending the proofs to the Arm IOMMU (SMMU). Development starts in QEMU; the ZCU102 board is the first candidate for real hardware.

## 1. Goal

**A container platform whose security is proven end to end.** Workloads from different owners share the same hardware, and every piece of software that could break their separation, from the orchestrator that decides what runs to the kernel that enforces it, is machine-proven. Security rests on mathematics, not on testing. Only the hardware and the owners' signing keys are taken on trust.

Properties the project proves:

| Property | What is proven | Statements |
|---|---|---|
| **Isolation** | Pods cannot read or change each other's memory or devices; the node VM cannot reach pod memory | P1–P4 |
| **Control over what is started and connected** | Each signature by an object's own owner authorizes one unique action, once; pods join a platform network or attach a volume only with the approval of its owner; only approved and attested machines join the cluster; only admitted owner keys can create objects, and the cluster owner has no access to other owners' pods; a node starts exactly the committed pods, as declared; the platform lets nothing into a running pod except owner-signed exec, log and debug requests | O1, O5, O6, O9–O11, O13, P6 |
| **Confidentiality of secrets and data** | The platform never sees secrets in plaintext; pod volumes, traffic on platform networks and control-plane data stay encrypted with keys the node VM never holds; attestation reports tell each owner's key broker exactly what a pod runs | P5, P7, O7 |
| **Consistency of cluster state** | All nodes see one committed history, which cannot be forged or rolled back unnoticed; every placement fits resources and constraints | O2, O4, O7 |
| **Liveness of the control core** | Controllers eventually reach the desired state, as long as the untrusted parts cooperate | O3 |

One top-level theorem (O8) combines these statements, so that no gap is left between components.

These hold assuming the CPU, IOMMU and firmware below the kernel behave as documented, and that owners keep their signing keys safe.

**Not proven:** what happens inside a pod (section 1.2), workloads, guest kernels, VMMs, drivers, the scheduler's choices, add-ons, performance and availability. A compromised component can still refuse or delay pods, but cannot break any of the properties above.

### 1.1 Non-goals

- Guaranteeing anything that happens outside the platform, such as how owners create, store or pass on signed requests before submitting them, or what outside networks and systems do. The guarantees start when a request reaches the API front end.
- Proving that only approved or harmless code runs inside a pod. The project proves isolation and control around the pod, not the behaviour of its content.
- Proving upstream Kubernetes, container runtimes, guest kernels, drivers or VMMs correct. Upstream Kubernetes is replaced by a minimal provable orchestrator that speaks a subset of its API (section 5).
- Guaranteeing availability. A compromised node VM can still refuse to start or serve a pod.
- Protecting against timing and cache side channels, unless pods get dedicated cores or seL4 time protection is used.
- Proving the CPU silicon, microcode or vendor firmware (SMM, AMD PSP, Intel ME).
- Isolation between containers inside the same pod. They share one guest kernel, so a pod is the unit of trust.

### 1.2 Running dangerous software

A pod may run untrusted, vulnerable or malicious software, and its guest kernel may be fully compromised. The proofs assume nothing about its content. Such a pod still cannot:

- read or change other pods, the node VM's memory or the platform (P1–P4);
- use a device, network or channel that its signed manifest does not declare (P2, O5);
- join a platform network or attach a volume without its owner's approval (O9);
- start other pods or change the cluster state without an owner's signature (O1, O5).

**Network access is the limit of this guarantee.** A pod gets no network unless its signed manifest declares one. Without a network, its software has no intended channel to the outside; side channels remain out of scope (section 4.3). With a network, it can send out any data the pod holds and attack the systems it can reach, so owners should declare only the connections they need.

## 2. Threat model

| Attacker | In scope | Covered by |
|---|---|---|
| Malicious workload in a pod | Yes | seL4 proof + VM manager proof |
| Compromised node VM (device drivers, virtio backends) | Yes | seL4 proof + VM manager proof; pods use SR-IOV virtual functions, configured only through a checker (P8); crypto component for log storage, node links and virtio I/O; virtio backends run in a node VM per owner, so no node VM sees the I/O of two owners (D22) |
| Compromised VMM of another pod | Yes | seL4 confines each VMM to its own pod |
| Malicious or buggy DMA device, or one misused by a compromised node VM | Yes | IOMMU (SMMU), configured by the VM manager (P4; IOMMU hardware trusted) |
| Physical memory attacks (cold boot, DIMM theft, bus snooping) | Optional | CPU memory encryption (TME-MK / SME, or confidential pods) |
| Cloud operator or host admin | Next step | Confidential pods (Intel TDX or AMD SEV-SNP) with attestation |
| Compromised orchestrator component (scheduler, add-ons) | Yes, except availability | Proven orchestrator core (O1–O11, O13), owner-signed access only (P6), attestation (P7) |
| Replayed manifests, deletions or exec requests | Yes | One signature, one action (O1, section 5.6) |
| Forged, replayed or rolled-back control-plane messages and log storage | Yes | Crypto component + replicated log (O7) |
| Attacker adds a pod to another owner's platform network | Yes | Network owner's approval (O9, section 5.7) |
| Attacker attaches another owner's volume to their own pod | Yes | Volume owner's approval (O9, section 5.7) |
| Attacker adds a fake node to the cluster | Yes | Signed approval + attestation (O10, section 5.8) |
| Machine on the links between nodes | Yes, except availability | Encrypted and authenticated traffic (P5, O7) |
| Approved pod attacks others on the same network | No | The network owner allowed the connection; memory isolation still holds (P1–P4) |
| Machine added to an outside network | No | The platform does not control who joins it |
| Stolen owner signing key | No | Key management is the owner's responsibility (HSM recommended) |
| CPU, microcode or firmware below seL4 | No | Assumed |
| Side channels | No | Assumed, unless mitigated by core dedication or time protection |

## 3. Architecture

### 3.1 Node layout (hardware at the bottom)

```
 Confidential pods (next step):            Plain pod: proven boundary
 TDX or SEV-SNP encryption added
+--------------+ +--------------+ +--------------+ +---------------------+
| Pod VM A     | | Pod VM B     | | Pod VM C     | | Node VM (Linux)     |
| (confid.)    | | (confid.)    | | (plain VM)   | | device drivers,     |
| guest Linux  | | guest Linux  | | guest Linux  | | PF drivers (no      |
| agent+policy | | agent+policy | | agent+policy | | config rights)      |
+--------------+ +--------------+ +--------------+ +---------------------+
| VMM (A)      | | VMM (B)      | | VMM (C)      |
+--------------+ +--------------+ +--------------+
+---------------------------------------------+ +-------------------------+
| VM manager (to prove): per-pod resources,   |<| Node agent (to prove):  |
| wipe on reuse, DMA confinement, attestation | | replaces kubelet; runs  |
|                                             | | exactly committed pods  |
+---------------------------------------------+ +-------------------------+
| Crypto component (to prove): encrypts pod I/O, log storage, node links  |
| Orchestrator core (to prove; control-plane nodes): API front end, log,  |
| controllers, placement checker                                          |
+-------------------------------------------------------------------------+
| seL4 microkernel (proven): VMs cannot access each other's memory        |
+---------------------------------+---------------------------------------+
| Next step: TDX Module (Intel,   |  plain VMs: seL4 sits directly on the |
| open) or SEV-SNP firmware (AMD) |  silicon                              |
+---------------------------------+---------------------------------------+
| Silicon, microcode, SMM, PSP/ME, IOMMU, memory encryption (trusted)     |
+-------------------------------------------------------------------------+
```

**Placement rule.** Every platform component that handles sensitive information in plaintext, or makes a security decision, runs natively on seL4 and is proven. Everything else runs in a VM/VMM scope and either sees only ciphertext or belongs to a single owner.

### 3.2 Trust levels

| Level | Meaning | Components |
|---|---|---|
| **Proven** | Machine-checked proof exists | seL4 kernel (functional correctness and integrity on AArch64, one core; DMA not covered; its confidentiality proof covers only static systems, see `platform-coverage.md`) |
| **Verification target** | Must be proven as part of this project | VM manager, node agent, orchestrator core (API front end, replicated log, controllers, placement checker), crypto component; next step: the TDX Module |
| **Trusted by its own pod only** | Unproven, but confinement is proven | VMM of each pod, the pod's own guest kernel and in-pod agent, each owner's key broker (trusted by that owner's pods only) |
| **Untrusted, contained** | May be fully compromised without breaking the claim | Node VM (drivers), scheduler, DNS, ingress, metrics, logging, all workloads |
| **Trusted, not proven** | Assumed correct | CPU silicon, microcode, SMM, PSP/ME, IOMMU hardware, memory encryption engine, GPU firmware |

### 3.3 Components

**seL4 microkernel.** About 9,300 lines of C and assembly, with machine-checked proofs of functional correctness, integrity and confidentiality (non-interference) for specific platforms and configurations. Provides virtual CPUs and stage-2 / EPT memory management and forwards VM exits to the VMMs. seL4 itself is in production (cars, aircraft, satellites). It hasn't been used as a Kubernetes server host.

**VM manager (new, to be built and proven).** A small user-level component, a few thousand lines. It is the only component holding the capabilities needed to create VMs. Interface:

- `create_pod(kernel, image, memory, vcpus) -> pod_id`
- `destroy_pod(pod_id)`
- `assign_device(pod_id, device)` / `release_device(device)`
- `create_channel(pod_id, crypto)` for virtio queues, only for devices without SR-IOV; the crypto component has its own channel to the node VM of the pod's owner (D22), which is revoked when the pod is destroyed
- `bind_function(vf, networks, volumes)` from the node agent sets the binding table; configuration commands for physical functions proposed by the node VM pass a checker against that table (P8)
- `attest(report_data) -> report`, called by a pod to get its signed attestation report

Responsibilities: create and destroy pod VMs on demand, give each pod disjoint memory and capabilities, wipe memory on reuse (through seL4's retype, which zeroes memory), program the IOMMU so each DMA device, including those driven by the node VM, reaches only the memory of the one VM it is assigned to, and reset devices before reassigning them. For plain-VM pods it also measures each pod's kernel, image and agent policy at creation and signs an attestation report with a TPM-bound key.

**Node agent (new, to be built and proven).** Runs natively on seL4 next to the VM manager and replaces kubelet. It reads the committed desired state from the replicated log and asks the VM manager to start exactly those pods, with the declared image digests, resources, networks and secret references. It has no mutation interface. It checks the owner's signature on every exec, log and debug request itself and forwards only valid ones to the pod (P6, section 5.5).

**VMM (one per pod).** User-level program (based on libsel4vm or libvmm) that loads the guest kernel, emulates the interrupt controller and timers, and serves virtio devices. Unproven. Each VMM holds capabilities only for its own pod, so a VMM bug affects only that pod.

**Node VM.** Ordinary Linux running only device drivers. Fully untrusted. Pods use SR-IOV virtual functions directly (D11), so the node VM is not on their I/O path; it runs the drivers of the physical functions but cannot configure them: it proposes configuration commands, and the checker in the VM manager accepts only those that match the binding table (P8). For devices without SR-IOV, pod I/O goes through virtio to a separate node VM per owner (D22): a shared node VM would see whether and how much each pod sends, and could pass that on between owners even if everything is encrypted. Such a device is either given whole to one owner's node VM, or driven by the shared node VM with the crypto component padding all pod traffic to it; a driver VM that sees several owners' traffic is a shared node VM again (D22). It never gets capabilities to pod memory and cannot start or change pods. It can later shrink further or disappear if drivers move to seL4's driver framework (as in LionsOS).

**Pod groups (D12).** By default every pod is its own VM. An owner may sign a `PodGroup`: its pods then share one VM with one guest kernel and one set of virtual functions, which saves memory and virtual functions. Inside the group, only the untrusted guest kernel keeps the pods apart; this is the owner's choice and changes nothing between owners. The platform can stop only the whole VM, so a change or deletion of a member restarts the group's VM, while a new pod may join a running one, up to the number of members the owner signed. Networks and volumes are joined by the whole group (O13).

**In-pod agent.** Inside each pod VM, starts the containers listed in the pod's policy and ends the encrypted exec sessions. It is not proven: it runs on the pod's guest kernel, so a compromised guest can bypass it. That affects only its own pod, and no proof depends on it.

**Orchestrator core (new, to be built and proven).** The API front end, replicated log, controllers and placement checker run natively on seL4 on the control-plane nodes, never in a Linux VM. Network stacks and disk drivers stay in the node VM, which carries only encrypted and authenticated messages and blocks (O7).

**Key broker (one per owner).** Runs in the VM/VMM scope, as a pod of the owner whose secrets it holds. It checks a pod's attestation report (P7) and then sends the secrets encrypted to that pod. It is not proven: a faulty broker can expose only its own owner's secrets. Manifests and the log hold only secret references. The owner provisions the broker's first secrets directly, after checking its attestation report.

**Crypto component (new, required, to be proven).** Runs natively on seL4, below all VMs. Every byte a pod sends to a disk or platform network passes through it before it reaches the node VM, and neither the pod nor the node VM can bypass it. The orchestrator core's traffic takes the same path. It encrypts and authenticates pod network traffic (an IPsec- or WireGuard-style tunnel per pod) and disk blocks, as well as the replicated log's storage and the traffic between nodes. Keys stay inside the component. It also keeps a fingerprint of each volume's current state, so that it can refuse old blocks returned by the node VM. The fingerprint is recorded in the replicated log, so that it survives a restart. It is built on verified crypto libraries (HACL\*, EverCrypt, fiat-crypto or libjade), which come with proofs of correctness and constant-time execution.

**Confidential-VM firmware (next step, for confidential pods).** Confidential pods add memory encryption that also protects against the operator and physical attacks. Three hardware paths are considered:

- **Intel TDX.** The open-source TDX Module runs in SEAM mode, more privileged than seL4. It manages the PAMT (page ownership), Secure EPT (TD page tables) and per-TD keys: about 46k hand-written lines in 1.5 and about 60k in 2.0, plus about 12k lines of generated tables. Because it controls TD page tables, TD pods depend on its correctness, so it must be proven (T1–T7).
- **AMD SEV-SNP.** seL4 keeps writing the nested page tables; the CPU's Reverse Map Table (RMP) adds a hardware check that each page belongs to at most one guest, and the firmware on AMD's Platform Security Processor (PSP) manages keys, page state and attestation. This fits a proven hypervisor better, because SNP only adds restrictions on top of what seL4 sets up. AMD published the source of one SEV firmware version in 2023 ([AMD-ASPFW](https://github.com/amd/AMD-ASPFW)), under a restrictive license and without the rest of the PSP firmware. This is not enough to prove what runs on current CPUs, so it stays trusted (A1–A3).
- **Arm CCA.** This path fits the first platform, AArch64. The Realm Management Monitor (RMM) manages the memory of confidential VMs. Its reference implementation, [TF-RMM](https://github.com/TF-RMM/tf-rmm), is open source (BSD-3-Clause), and Arm has already checked parts of it with formal tools. It would be validated from its source code; the statements still have to be written.

**Root of trust and attestation.** Measured boot with a TPM or Caliptra. Keys are released only to the expected seL4 configuration. For confidential pods, attestation also covers the firmware: on Intel, MRSEAM must match the reproducible build of the proven TDX Module; on AMD, the VCEK-signed SNP report must show the expected launch measurement and firmware version.

### 3.4 Pod types

| | Plain-VM pod | Confidential pod (next step) |
|---|---|---|
| Boundary enforced by | seL4 + VM manager | seL4 + VM manager + TDX Module (Intel) or RMP + PSP firmware (AMD) |
| Protection from physical attacks and the operator | Only with TME-MK enabled | Yes (per-TD key with integrity) |
| Software in the boundary that is unproven | None, once the VM manager is proven | TDX Module until proven (Intel); PSP firmware, source only partly published (AMD) |
| Status when all project proofs are done | Proven except silicon | Intel: proven except silicon, once T1–T6 are done and the module is attested. AMD: proven except silicon and PSP firmware |

### 3.5 GPUs

- One whole GPU per pod VM, passed through with VFIO-style device assignment. No MIG, vGPU or time-slicing across tenants.
- The IOMMU confines the GPU's DMA to its pod. The VM manager programs it.
- The GPU driver runs inside the pod VM, not the node VM.
- The GPU is reset and its memory wiped before reassignment. Whether a reset really clears memory depends on GPU firmware (leftover-memory leaks have happened, e.g. LeftoverLocals, 2024).
- Trusted, not proven: IOMMU hardware and GPU firmware. seL4's IOMMU support exists but isn't in its verified configuration yet.
- Interim option for GPU nodes: NVIDIA Confidential Containers (Kata + GPU Operator) on SEV-SNP or TDX hosts with H100, H200, B200 or B300 GPUs. Trust then rests on CPU and GPU firmware rather than proofs.

## 4. Proof obligations

Every theorem must allow exactly the intended channels (assigned virtual functions, virtio queues where there is no SR-IOV, the VM manager's interface) and nothing else.

### 4.1 seL4 with plain VMs

| # | Statement | Proven by | Status |
|---|---|---|---|
| P1 | A component can only change or learn what its capabilities allow | seL4 kernel (change); to prove for qed8s (learn) | *Change:* proven on AArch64 for one core, assuming DMA devices are confined (P4). *Learn:* seL4's confidentiality proof does not cover pods created at runtime, so this needs our own proof (`platform-coverage.md`, G5) |
| P2 | Each pod gets only its own memory, vCPUs and channels; the node VM never gets pod memory | VM manager | To prove |
| P3 | Pod memory is wiped before reuse | VM manager + seL4 retype | To prove (zeroing on retype helps) |
| P4 | Each DMA device, including those driven by the node VM, can access only the memory of the one VM it is assigned to, and is reset before it is reassigned | VM manager + seL4 + IOMMU (SMMU) | To prove; needs the seL4 proofs extended to the SMMU; IOMMU hardware trusted |
| P5 | Pod volumes and traffic on platform networks leave encrypted and authenticated; the node VM never holds keys; old volume data returned by the node VM is detected and refused. Traffic to outside networks is not covered: pods protect it themselves, for example with TLS | Crypto component | To prove (required); verified crypto libraries exist |
| P6 | The platform passes an exec, log or debug request to a pod only if the pod's owner signed exactly that action and it has not been used before | Node agent | To prove |
| P7 | A pod's attestation report states exactly the kernel, image and policy that were loaded at start (not what the pod does afterwards) | VM manager (plain pods) / TDX or SEV-SNP (confidential pods) | To prove |
| P8 | A virtual function assigned to a pod is bound only to networks and volumes that pod may use, with their keys; the node VM proposes configuration commands for physical functions but never configures a device itself | VM manager (checker) + crypto component (keys) | To prove; SR-IOV device trusted to keep functions apart (X11, X12) |

### 4.2 Confidential pods (next step)

Intel TDX and AMD SEV-SNP do not exist on AArch64, the first platform. This step needs either an x86 version of qed8s, whose kernel proofs do not cover virtualization today, or Arm CCA, which would need its own statements. The statements below apply to the x86 path.

**Intel TDX pods**

| # | Statement | Proven by | Status |
|---|---|---|---|
| T1 | Each physical page has at most one owner (PAMT) | TDX Module | Not proven |
| T2 | Secure EPT maps only pages the TD owns | TDX Module | Not proven |
| T3 | No host call sequence, on any cores, breaks T1 and T2 | TDX Module | Partly checked: 22 functions, 418 tasks (TACAS 2026) |
| T4 | Pages are reclaimed and flushed before reuse | TDX Module | Not proven |
| T5 | TD registers are saved and cleared on every exit | TDX Module | Not proven |
| T6 | A TD's memory can only be decrypted for that TD: own key ID, key never leaves the CPU, key ID not reused before a full flush | TDX Module + CPU encryption engine | Not proven; key handling provable, engine assumed |
| T7 | The one TDX Module on the machine is the proven build (MRSEAM matches the reproducible build) | Remote attestation | Check at every pod start (a check, not a proof) |

**AMD SEV-SNP pods**

| # | Statement | Proven by | Status |
|---|---|---|---|
| A1 | seL4 still writes the nested page tables; the CPU's RMP additionally gives each page at most one owner guest | seL4 + CPU RMP checks + PSP firmware | seL4 part not proven on x86 today; RMP and PSP firmware trusted |
| A2 | A guest's memory is encrypted with its own key, which never leaves the PSP | PSP firmware + CPU encryption engine | Trusted, not provable today (source only partly published) |
| A3 | The SNP attestation report, signed with the chip's VCEK key, states exactly the launch measurement and firmware version | Remote attestation | Check at every pod start (a check, not a proof) |

### 4.3 Assumptions (never proven)

- The CPU and IOMMU behave as documented.
- Firmware below seL4 (on Arm, the EL3 firmware; on x86, SMM, microcode, AMD PSP and Intel ME) does not interfere.
- seL4's boot code, assembly, and cache and TLB handling are correct.
- The compilers and linkers are correct, where no binary proof exists (AArch64 today), and so are the proof checkers.
- The CPU's memory encryption engine works.
- Timing side channels are out of scope unless pods get dedicated cores or seL4 time protection.
- The proofs cover the exact seL4 configuration and platform deployed.
- The specifications are reviewed: top-level theorems must be short and human-readable, and design-level analysis (Tamarin, TLA+) is used where useful.

## 5. Minimal provable orchestrator

Upstream Kubernetes (millions of lines of Go) cannot be proven, and a compromised control plane could otherwise exec into pods, inject sidecars, swap images, reroute networks or start look-alike pods to collect secrets. Instead of hardening it, the design replaces its security-relevant parts with a small proven core that speaks a subset of the Kubernetes API.

### 5.1 Principle

Split the orchestrator into:

- **What must be correct for security**: small, proven.
- **What must be correct for usefulness** (scheduling quality, autoscaling, DNS, ingress, metrics, logging): untrusted. It can only hurt availability, never isolation.

Untrusted components that make decisions (the scheduler, autoscalers) are paired with a small **proven checker** that accepts or rejects their output. Proving a checker is far easier than proving an optimizer.

### 5.2 Components

```
 Owner (signs manifests)
        |
        v
+--------------+   +--------------+   +--------------+   +--------------+   +--------------+   +---------+
| API front end|-->| Replicated   |-->| Controllers  |-->| Node agent   |-->| VM manager   |-->| Pod VMs |
| (proven)     |   | log (proven) |   | (proven)     |   | (proven)     |   | (proven)     |   |         |
+--------------+   +--------------+   +--------------+   +--------------+   +--------------+   +---------+
                          ^
+--------------+   +--------------+          DNS, ingress, metrics, logging:
| Scheduler    |-->| Placement    |          ordinary pods, untrusted
| (untrusted)  |   | checker      |
+--------------+   | (proven)     |
                   +--------------+
```

| Component | Replaces | Trust | Rough size | Builds on |
|---|---|---|---|---|
| API front end: accepts only owner-signed manifests for a small API subset (Pod, Deployment, ConfigMap, Secret reference) | kube-apiserver + admission | Proven | a few k lines + verified crypto | HACL\*, EverCrypt |
| Replicated desired-state log | etcd | Proven | 5–10k lines | IronFleet (Dafny), Verdi (Coq Raft) |
| Controllers (Deployment, ReplicaSet) | controller-manager | Proven | a few k lines each | Anvil + Verus (proven liveness of Kubernetes controllers) |
| Node agent on seL4 | kubelet | Proven | a few k lines | seL4 Microkit |
| Placement checker | (new) | Proven | ~1k lines | |
| Scheduler | kube-scheduler | Untrusted | any | |
| DNS, ingress, metrics, logging | add-ons | Untrusted, run as pods | any | |

Estimated proven core: **20–40k lines**, written for verification (Rust/Verus or Dafny) rather than retrofitted.

### 5.3 Proof obligations

| # | Statement | Proven by | Builds on |
|---|---|---|---|
| O1 | Each signature authorizes exactly one unique action, once: an action is accepted only if it is signed by the object's own owner, whose key is fixed when the object is created, has not been used before and applies to the object's current version (section 5.6) | API front end + replicated log | Verified signature verification, O2 |
| O2 | The desired-state log is linearizable and survives node failures | Replicated log | IronFleet / Verdi |
| O3 | Controllers eventually reconcile, and never create or recreate pods outside the currently committed signed specs | Controllers | Anvil ("eventually stable reconciliation") |
| O4 | Every placement fits node resources and constraints | Placement checker | |
| O5 | A node starts exactly the committed pods, with the declared images, resources, networks and secret references, and gives them no undeclared network or channel; every start, restart and connect is a log entry that is accepted only if it is still allowed at that point | Node agent + replicated log | O2, O7, P2 |
| O6 | Every exec session is recorded in the replicated log before it starts | Node agent + replicated log | O2 |
| O7 | Control-plane messages and stored log data are encrypted and authenticated; the node VM cannot read or forge them, and replayed messages or rolled-back storage are detected | Crypto component + replicated log | P5, O2 |
| O8 | End-to-end theorem: the guarantees of each component imply the assumptions of the next, and together they imply every property in section 1 | Composition proof | P1–P8, O1–O7, O9–O11, O13 |
| O9 | A pod is connected to a platform network or volume, and its keys are used for that pod, only if both the pod's owner and the owner of the network or volume signed their agreement; after a withdrawal is committed, it cannot be connected again without a new approval | API front end + node agent + crypto component | O1, O2, P5 |
| O10 | A machine receives pods, cluster keys or log data only after a signed approval by the cluster owner and a successful attestation of the expected proven software; a removed machine needs a new approval | API front end + crypto component + attestation | O1, O7; measured boot |
| O11 | Only owner keys admitted by the cluster owner can create objects. Each key is unique, is admitted at most once and is never reissued. The cluster owner's key gives no access to another owner's objects, pods or data | API front end + replicated log | O1, O2 |
| O13 | Pods of a pod group run in one VM only if the group's owner signed the group and owns every pod in it; the VM starts, or a pod joins it, only while the group and all its members are committed; it gets a network or volume only with an approval for the whole group; a pod is never removed from a running group VM, the VM is stopped instead | API front end + log + node agent + VM manager | O1, O2, O5, O9, P2 |

O8 makes the proof chain end to end: **owner signature → API front end → log → controllers → node agent → VM manager → seL4**. Only the assumptions in section 4.3 remain.

**Full coverage (O8).** Proofs made in different tools (Isabelle/HOL for seL4; Verus or Dafny for new components) do not combine automatically. Each interface therefore gets one shared specification, used as the guarantee on one side and the assumption on the other. A coverage table maps every property in section 1 to its statements, and every assumption to either another proof or section 4.3. Any step between tools that is not machine-checked must be listed as an assumption.

**Layers.** The proofs are built in layers: hardware model, kernel, separation, protected data, cluster state, node control, end to end. Each layer exports a minimal, self-contained set of statements, and the layer above uses only those. So each layer may use its own prover (`SPEC.md` section 8.3).

**Encryption alone does not stop rollback.** The node VM could return an old but correctly encrypted copy of the log. O7 therefore also needs a freshness check, such as comparing with a quorum of replicas at restart or a TPM monotonic counter.

### 5.4 What is given up

- Full Kubernetes compatibility: no CRDs, admission webhooks, or platform-initiated exec, attach and port-forward. Standard YAML for the supported subset still works; many operators and Helm charts won't.
- Ecosystem features (service mesh, autoscalers, storage provisioners) must be rebuilt or run as untrusted pods.

### 5.5 Owner-authorized exec

Exec is not forbidden; it is controlled by the pod's owner instead of the platform. What breaks provability is exec that platform credentials can trigger, with the session passing through the platform in plaintext.

1. **Signed request.** The owner signs an exec request naming the pod, the command (or an interactive shell), a time limit and a unique action ID (section 5.6).
2. **Check outside the pod.** The node agent on seL4 forwards the request only if the owner's signature is valid and the action has not been used before (P6, section 5.6). A compromised pod cannot affect this check.
3. **End-to-end encryption.** The session is encrypted between the owner's terminal and the in-pod agent, with a key bound to the pod's attestation. The orchestrator and node VM carry only ciphertext. If the pod's own guest is compromised, it can read its own sessions, so owners should not type secrets into a pod they do not trust.
4. **Audit.** Every session is recorded in the replicated log before it starts (O6). Multi-party approval (for example two owner signatures) is optional for production.

Logs and debug containers work the same way: logs are encrypted to the owner's key, and debug containers are owner-signed images. An exec session reaches only the pod it was signed for, so isolation between pods is unaffected.

### 5.6 One signature, one action

**Each signature authorizes exactly one unique action and can be used only once.** The signed request contains:

- the cluster ID;
- the operation (create, update, delete, network or volume approval, withdrawal, node approval, node removal, exec, logs, debug);
- the object's unique ID and, for changes to an existing object, the version being changed;
- a unique action ID;
- the content of the action, for example the manifest or the exec command.

The replicated log records each action when it is accepted and rejects any action ID it has seen before. A change is also rejected if the object is no longer at the version named in the request, so a signed but delayed update cannot overwrite a newer one.

It follows that:

- a deleted object can come back only through a new signed create action. It gets a new unique ID, so approvals given to the old object do not apply to it, even if the name is the same;
- a withdrawn network approval or a removed node needs a new signed approval, and a node also needs a new attestation;
- returning to an earlier configuration is a new action that the owner signs again.

**Work done by the platform itself.** Signing a Deployment is one action: committing that specification. While it is committed, controllers may start, restart and scale pods within it without further signatures (O3). Once it is deleted or replaced, they may not.

**Check before acting.** Each start or restart is itself a log entry, `Started(p, n)`, which the log accepts only if the instance is still desired at that point. The node agent starts the pod only after the entry is committed, so no pod starts after its deletion or change was committed. Each connect to a network or volume is a log entry `Connected(p, r, n)` in the same way, accepted only if the pod is still desired and still joined, so no pod is connected again after a committed withdrawal or after its own deletion or change. Reads of the log use a fresh nonce, so that an old answer cannot be replayed. A node that cannot reach the log keeps its running pods but cannot start or reconnect any. This affects only availability. The rule depends on the order of entries in the log, not on time.

### 5.7 Networks and volumes

Platform networks and volumes are objects with an owner, created by a signed request like any other (O1). Both follow the same rule: declaring one in a pod's manifest is not enough to use it.

1. **Approval.** If the pod and the network or volume have the same owner, the signed manifest is also the approval. Otherwise, the owner of the network or volume signs a separate approval naming it and the pod (or the Deployment that creates it), together with the pod's owner key, so that nobody else can use the approval by taking the pod's ID first (`SPEC.md`, D15).
2. **Two checks.** The API front end checks the approval before committing the manifest, and the node agent checks it again before connecting the pod.
3. **Separate keys.** The crypto component holds separate keys for each network and each volume, and uses them only for approved pods.
4. **Withdrawal.** The owner of the network or volume can withdraw an approval. The platform then disconnects the pod, and replaces the keys if it was a network, but how quickly this happens is not part of the proven claim: both owners had agreed to the connection.

A volume is attached on only one node at a time (P5). When a volume is deleted, its keys are destroyed, and a new volume with the same name gets new keys. Data that an approved pod has already read cannot be taken back.

Outside networks have no such control: the platform limits which pods may connect to them, not who else is on them. A pod's manifest must declare each outside network explicitly. The platform does not encrypt this traffic, and the node VM can read or change whatever the pod does not protect itself, for example with TLS.

### 5.8 Adding nodes to the cluster

A machine becomes a node only if both conditions hold:

1. **Approval.** The cluster owner signs an approval naming the machine's hardware identity (its TPM key).
2. **Attestation.** The machine proves through measured boot that it runs the expected seL4 configuration and proven components.

Before that, it gets no pods, cluster keys or log data. Attestation is repeated after every reboot. After a removal is committed, no pod can be started or connected on it, not even one that was already placed there (`SPEC.md`, D16). When a node is removed, the cluster's keys and those of every network it served are replaced. The cluster owner's key alone cannot admit a machine running other software, because attestation is always required. Physical attacks on an approved machine or its TPM remain out of scope until confidential pods are available.

### 5.9 Owners and the cluster owner

The cluster owner signs the admission of each owner key. Only admitted keys can create objects (O11).

**The cluster owner has no access.** They decide which owners and machines take part, and nothing more. Their key cannot change, delete or exec into another owner's objects, approve connections to another owner's networks, or read another owner's data.

**Keys are unique and never reissued.**

- Each owner key is admitted at most once. A removed key can never be admitted again.
- The owner key of an object never changes, and the cluster owner cannot assign a new key to an existing owner or object.
- Removing an owner key stops it from creating or updating objects. Its owner can still delete what exists.

**Consequence:** if an owner loses their key, nobody can manage their objects any more, and the only way forward is a new key with new objects. This is intended: any recovery path would also be a way for someone else to take over.

## 6. Project scope

### 6.1 In scope

**Engineering**

1. VM manager with dynamic pod VM creation and teardown, and attestation for plain-VM pods.
2. Node agent on seL4 (replaces kubelet).
3. Orchestrator core: API front end (signed manifests, API subset), replicated log, Deployment/ReplicaSet controllers, placement checker; untrusted scheduler.
4. In-pod agent (unproven, trusted by its own pod only).
5. AArch64 platform support: QEMU and ZCU102 first, an Arm server later; SR-IOV NIC and NVMe virtual functions for pods (D11), virtio (net, block) through a node VM per owner where there is no SR-IOV (D22), SMMU support, and GPU passthrough.
6. Crypto component for pod network and disk traffic, log storage and traffic between nodes.
7. Measured boot and remote attestation (TPM or Caliptra); per-owner key broker, run as a pod, that releases secrets to attested pods.

**Proofs**

8. Our own proof of confidentiality between pods created at runtime (P1), and VM manager theorems P2–P4 and P7, including the extension of the seL4 proofs to the SMMU (P4).
9. Node agent theorem P6 (owner-signed access only).
10. Orchestrator theorems O1–O11, O13, including owner-authorized exec, single-use signatures, use of networks and volumes, node admission, owner admission, pod groups and the end-to-end theorem.
11. Crypto component theorem P5.
12. Next step: confidential pods. seL4 host support for Intel TDX and AMD SEV-SNP guests; TDX Module theorems T1–T6; attestation checks (MRSEAM, SNP report).

**Optional**

13. Open firmware (coreboot + AMD openSIL) to shrink the unaudited code below seL4.

### 6.2 Out of scope

- Changes to upstream Kubernetes; compatibility beyond the supported API subset.
- Proving VMMs, guest kernels, drivers, the scheduler or add-ons.
- Availability guarantees.
- Who joins outside networks, and attacks between pods on a network that its owner approved.
- Hardware verification.
- Owner key management (HSM recommended).

### 6.3 Suggested phases

| Phase | Content | Exit criterion |
|---|---|---|
| 0. Platform choice and initial specification | Choose the CPU platform and confirm which seL4 proofs cover it (Arm vs x86, virtualization mode, IOMMU); write the initial specification: first versions of P1–P8 and O1–O11, O13, interfaces and channel model | Written list of covered proofs and gaps; initial specification reviewed |
| 1. Prototype | Static seL4 system (Microkit, in QEMU, then on the ZCU102) with node VM (drivers) + 2 pod VMs; virtio net/block, then SR-IOV virtual functions in QEMU (NVMe, igb); simple node agent | A pod starts from a signed manifest |
| 2. Dynamic pods | VM manager built directly on seL4, with create/destroy and attestation; in-pod agent with policy; crypto component | Pods created and deleted on demand; attestation report checked; pods use their own virtual functions and the node VM sees no pod I/O |
| 3. Orchestrator core | API front end, replicated log, controllers, untrusted scheduler + placement checker | Multi-node cluster runs signed Deployments; unapproved pods and nodes are rejected |
| 4. Final specification | Initial specification refined from the prototypes; formal statements P1–P8 and O1–O11, O13 reviewed; coverage table complete | Signed-off top-level theorems |
| 5. Proofs | P1 (confidentiality), P2–P8 and O1–O11, O13 proven, layer by layer (AI-assisted proving in Isabelle/HOL, Lean, Verus or Dafny) | Proofs check; assumptions list published |
| 6. Hardening | Key broker, GPU passthrough, red-team exercise | Red team report |
| 7. Next step: confidential pods | seL4 host support for TDX and SEV-SNP; T1–T6 proofs or adoption of Intel's results; MRSEAM and SNP report checks | Confidential pods running with attestation on Intel and AMD |

### 6.4 Effort indicators

- seL4: about 9.3k lines; its original proofs took around 10 person-years. AI-assisted proving is reducing this sharply (e.g. the xv6 kernel was verified in 102 days with AI agents in 2026).
- VM manager and node agent: a few thousand lines each, with simple, narrow properties.
- Orchestrator core: about 20–40k lines in total, reusing verified consensus (IronFleet, Verdi) and controller proofs (Anvil).
- TDX Module: about 60k lines in 2.0 and concurrent, so a full proof is a multi-year effort even with AI help. Most of the work is in the specification and the x86 model.

## 7. Risks and open questions

| Risk | Impact | Mitigation |
|---|---|---|
| seL4 proofs do not cover x86 virtualization | No proven x86 version | AArch64 first; revisit x86 later |
| seL4 multicore is not verified (planned for Q3 2028) | One core per proven node | Accept for the first release; follow the multikernel work |
| No verified seL4 port for Arm servers | First proven node is a development board | Port to an Arm server later, for example bare metal Graviton |
| seL4's proofs do not cover the IOMMU (SMMU) | A compromised node VM could reach any memory through a DMA device; P1–P4 are incomplete | Extend the proofs to the SMMU; until then, list correct SMMU setup as an assumption |
| I/O performance (every I/O crosses a VM boundary) | Throughput and latency | SR-IOV virtual functions assigned to pods (D11); shared-memory virtio through a node VM per owner (D22), batching and dedicated cores where there is no SR-IOV |
| Flawed specification | Proven but wrong | Short readable top-level theorems, design-level analysis, red teaming |
| Confidential-VM firmware runs below seL4 | Confidential pods depend on firmware: TDX Module unproven until T1–T6; AMD PSP firmware only partly published | Ship plain-VM pods first; treat confidential pods as "more protected, less proven"; prefer SEV-SNP's add-on checks where proofs are missing |
| Side channels | Information leakage between pods | Core dedication, time protection |
| Compromised scheduler or add-ons | Pods delayed or refused | Availability is out of scope; placement checker, signed manifests and attestation keep isolation intact |
| Stolen owner signing key | Attacker can submit valid manifests | HSM-held keys, multi-party signing for production |
| Loss of Kubernetes ecosystem compatibility | Adoption | Support the most-used API subset first; run add-ons as untrusted pods |
| seL4's confidentiality proof covers only static systems | Confidentiality between dynamic pods is not proven | Our own confidentiality proof on top of seL4's functional correctness; ask seL4 proof experts early |

**Open questions**

- How are core updates (seL4 and the proven components) approved? The cluster owner alone cannot decide, because a manipulated version could read the pods on its node (`SPEC.md`, D6).
- Which freshness check for the log: replica quorum, TPM counter or both?
- Are GPU nodes part of the first release, or served by Confidential Containers in the interim?
- Which confidential path: Arm CCA on the first platform, or an x86 version with Intel TDX (open, provable firmware) or AMD SEV-SNP (seL4 keeps the page tables, firmware only partly published)?
- Which Kubernetes API subset is needed first (Pods and Deployments only, or also Services, Jobs, StatefulSets)?
- Which prover for each layer above seL4: Verus, Dafny, Lean, or Rust in Isabelle/HOL with AutoCorrode (the same prover as seL4)?
