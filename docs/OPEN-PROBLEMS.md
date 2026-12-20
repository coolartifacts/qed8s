# Open problems

These are the questions qed8s cannot answer yet. Each one blocks or weakens part of the goal, and many need knowledge we don't have. If you can help with one, say so in the [forum](https://github.com/coolartifacts/qed8s/discussions) and name its number, for example "OP3".

Each problem keeps its original ID from the other documents in brackets, for example (G5) or (D4).

**Status:** *open* means nobody is working on it yet. *Direction chosen* means we know the approach, but the work has not started.

## A. Proof foundations: seL4

### OP1. Confidentiality between pods created at runtime (G5, D8)

**Status:** our own theorem is proven in Isabelle on an abstract model of one node ([DESIGN-PROOFS.md](DESIGN-PROOFS.md) section 5). Open: that seL4 and the VM manager implement this model. **Help wanted from:** seL4 proof experts.

seL4's confidentiality theorem assumes a fixed system. qed8s creates and deletes pods while running, so we need our own theorem, to be connected to seL4 through its functional correctness proof. Details are in [platform coverage, G5](platform-coverage.md#g5-the-confidentiality-proof-does-not-fit-qed8s). Before we connect the two, we would like experts to check our reading of the existing proofs:

1. Does the infoflow theorem rule out such a system, because it assumes one fixed policy and `domain_sep_inv False`, which also keeps the virtual timer and vGIC maintenance interrupts inactive?
2. If a component shares memory in both directions with all VMs, do the rules of `subjectReads` connect all VMs, so that the theorem says nothing about separation between them? Is there a better way to model such a component?
3. Can `call_kernel_integrity` be applied call by call, with a policy that changes whenever the VM manager creates or destroys a VM?
4. Which parts of the infoflow proof would you reuse for a new confidentiality theorem?
5. Is anyone working on confidentiality for dynamic systems?
6. seL4's theorem allows no interrupts except the kernel's timer. The kernel code suggests that a VM's virtual timer only fires while that VM runs, and is delivered only to its own VMM. Is "only interrupts of the running VM" a sound replacement for this condition? And can device interrupts of the driver VM be allowed, since that VM already influences pods through virtio and sees only ciphertext? Our reasoning is in [platform coverage, G5](platform-coverage.md#g5-the-confidentiality-proof-does-not-fit-qed8s).

### OP2. Device memory access through the SMMU (G1)

**Status:** direction chosen: extend the proofs to the SMMU. **Help wanted from:** seL4 kernel and proof developers, Arm SMMUv3 experts.

The driver VM is untrusted. Without a proven IOMMU, it could use a DMA device to read or overwrite any memory, including the kernel's. This blocks the main claim for every pod. seL4 already has a driver for the SMMU-500 (SMMUv2), enabled only for the NVIDIA Jetson TX2, and the proofs do not include it. Our candidate board, the ZCU102, has the same SMMU type. So the main work is the proof. Open points: does the driver work on the ZCU102, how should the SMMU be modelled in the proofs, and is anyone already working on this? Servers use SMMUv3, for which seL4 has no driver yet.

### OP3. Multicore (G2)

**Status:** open; one core per node for the first release. **Help wanted from:** people following the seL4 multikernel work.

Multicore seL4 is not verified. The planned multikernel gives each core its own kernel and memory. Can one pod VM span several kernel instances, or is each pod limited to one core?

### OP4. Kernel configuration for a dynamic system (G3)

**Status:** open. **Help wanted from:** seL4 developers.

From Phase 2 on, the VM manager runs directly on seL4. Should it use the non-MCS kernel, which is proven today, or MCS, which controls CPU time better but whose integrity and confidentiality proofs on AArch64 have no date yet?

### OP5. Trusted kernel parts (platform coverage, "Other gaps")

**Status:** open. **Help wanted from:** anyone with experience in verified boot or binary verification.

Boot code, assembly, cache and TLB handling are assumed correct. Which of these can be reduced for our platform, and how? The compiler is a separate problem, OP17.

## B. Design decisions

### OP6. Rollback of the log after a restart (D4)

**Status:** open. **Help wanted from:** distributed systems experts.

A replica that restarts could be given an old copy of the log. A quorum of other replicas needs no special hardware, but does not help if all replicas restart together. A hardware counter (TPM) would. Which one, or both?

### OP7. Starting the first node (D5)

**Status:** proposal in `SPEC.md`. **Help wanted from:** reviewers.

Approvals are stored in the log, but the log needs a node to run on. The proposal: the cluster owner signs a first configuration, and every owner checks the attestation before using the cluster. Is anything missing?

### OP8. Updating the proven core (D6)

**Status:** open. **Help wanted from:** anyone who has thought about update approval in high-assurance systems.

How is a new proven version of seL4 and our components approved, and an old one retired? The cluster owner alone must not decide: a manipulated version on one node could read the pods there.

### OP9. Key management for networks and volumes (D7)

**Status:** open; needed before Phase 2. **Help wanted from:** cryptographers and protocol designers.

How are the keys of platform networks and volumes created, distributed and replaced, so that only approved pods ever use them?

## C. Platform

### OP10. Path to confidential pods

**Status:** open; Arm CCA preferred. **Help wanted from:** Arm CCA and TF-RMM developers.

Confidential pods also protect against the operator of the machine. On AArch64 this means Arm CCA, whose firmware, [TF-RMM](https://github.com/TF-RMM/tf-rmm), is open source. The statements to prove for it still have to be written. The alternative is an x86 version with Intel TDX, whose kernel proofs do not cover virtualization today.

### OP11. A server to run on (G4)

**Status:** open. **Help wanted from:** people who have ported seL4.

seL4 is verified on development boards, not on Arm servers. What would a port to bare metal AWS Graviton involve, including the SMMU and measured boot?

### OP12. Performance

**Status:** to measure from Phase 2. **Help wanted from:** virtio and VMM developers.

Pods are to use their own SR-IOV virtual functions (decision D11 in `SPEC.md`). How close does this get to ordinary VMs? For devices without SR-IOV, every disk and network access crosses at least two VM boundaries and is encrypted in software. How much does that cost?

## D. Method and tools

### OP13. Which prover for our own components

**Status:** open. **Help wanted from:** people who have used Verus, Dafny or Isabelle/HOL with Rust.

The proofs are built in layers, and each layer may use its own prover ([SPEC.md](SPEC.md) section 8.3). The layers directly on seL4 stay in Isabelle/HOL, because seL4's proofs are there. For the upper layers, candidates are Verus, Dafny, Lean, or Rust in Isabelle/HOL with AutoCorrode. Which tool fits which layer best?

The condition: what a layer exports to the next must be minimal and self-contained. Where it is written down again in another tool, a person checks that both versions say the same. How can this check be kept small, or even automated?

### OP14. Finding design errors before proving

**Status:** planned. **Help wanted from:** TLA+ users.

We plan to model the log and the most important approval rules (O1, O5, O9) in TLA+, to find design errors early.

### OP15. Is the specification right?

**Status:** always open. **Help wanted from:** everyone.

A proof only shows that the code matches the specification. If a statement in [SPEC.md](SPEC.md) is too weak, or an attack is not covered by any statement, the proofs will not catch it. Every review helps, especially from people who did not write the statements.

### OP17. Trusting the compiler

**Status:** open; assumed for now (assumption X5 in [SPEC.md](SPEC.md) section 9). **Help wanted from:** people who have worked on binary verification or verified compilers.

The proofs cover source code, but the machine runs the compiled binary. No Rust compiler is formally verified: certified toolchains such as Ferrocene are qualified by testing for safety standards, not proven, and rustc's backend, LLVM, is not verified either. seL4 itself is compiled with an unverified C compiler. Two ways to shrink this assumption:

1. **Check each binary instead of the compiler** (translation validation): prove for every build that the machine code does what the source says. seL4 does this on some platforms, but not yet on AArch64. Doing it for AArch64 would cover seL4 and our own components.
2. **Use a verified compiler for the smallest, most critical parts,** for example CompCert for C, or CakeML for code generated from Isabelle/HOL.

Which way fits which component, and how much work is each?

## E. Scope

### OP16. Which part of the Kubernetes API comes first

**Status:** open. **Help wanted from:** people who run Kubernetes in production.

Pods and Deployments only, or also Services, Jobs and StatefulSets? Which features do real workloads need?
