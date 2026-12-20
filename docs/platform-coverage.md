# Platform coverage: which seL4 proofs cover qed8s

*Draft, 16 December 2026. Phase 0 deliverable, see `DESIGN.md` section 6.3.*

## 1. Result

**Recommendation: build first on 64-bit Arm (seL4 configuration `AARCH64`, hypervisor mode, one core, non-MCS).** It is the only listed configuration that combines virtual machines with integrity and confidentiality proofs. x86 has neither proven virtualization nor listed security proofs.

Even on Arm, no verified configuration covers everything qed8s needs. There are five main gaps:

| # | Gap | Effect on qed8s |
|---|---|---|
| G1 | DMA and the IOMMU are outside the proofs | **Blocks the main claim.** The untrusted node VM drives DMA devices, so P1, P2 and P4 are not covered until this is closed |
| G2 | Multicore is not verified | Proven nodes are limited to one core for now |
| G3 | Microkit uses the MCS kernel, whose AArch64 verification is not finished | A Microkit-based prototype does not run on a verified kernel |
| G4 | No server-class Arm machine is on seL4's hardware list | The first proven platform is a development board |
| G5 | seL4's confidentiality theorem requires a static system without device or virtual timer interrupts | **Blocks the confidentiality claim.** qed8s needs its own confidentiality proof |

## 2. What qed8s needs, by configuration

"Not listed" means that the seL4 page does not name the property for that configuration. It is treated here as not proven.

| Need | ARM (32-bit) | ARM_HYP (32-bit) | **AARCH64** | RISCV64 | X64 |
|---|---|---|---|---|---|
| Hypervisor mode (pods are VMs) | No | Yes | **Yes** | No | No (VT-x excluded) |
| Functional correctness (C) | Yes | Yes | **Yes** | Yes, no fast path | Yes, no fast path |
| Integrity | Yes | Not listed | **Yes** | Yes | Not listed |
| Confidentiality | Yes | Not listed | **Yes** | Yes | Not listed |
| Binary correctness | Yes | Not listed | Not listed | Not listed | Not listed |
| System initialiser (capDL) | Yes, model level | Not listed | Not listed | Not listed | Not listed |
| Floating point | No | No | **Yes** | No | Yes |
| IOMMU / SMMU | No | No | **No** | No | No |
| Kernel startup at boot | No | No | **No** | No | No |

Source: [S1]. The IOMMU and boot exclusions apply to all verified configurations.

## 3. Gaps in detail

### G1. DMA and IOMMU

- None of the verified configurations takes device address translation into account [S1].
- The proofs assume that DMA devices are absent or do not misbehave. Otherwise, their drivers must be verified too [S2].
- qed8s does the opposite: the node VM and its drivers are untrusted. Without a proven IOMMU, a compromised node VM could use a device to read or overwrite any memory, including the kernel's. **This affects every pod, not only GPU passthrough.**
- The kernel contains a driver for the Arm SMMU-500 (SMMUv2), with capabilities for device streams and their address spaces [S18]. It can only be enabled for one AArch64 board, the NVIDIA Jetson TX2. There is no SMMUv3 driver, which server processors use. A 2023 summit talk describes an SMMUv3 port by a third party [S7]. I found no evidence that it was merged.
- **The proofs do not include the SMMU.** The AArch64 proof model contains only placeholders for it, for example "TODO AARCH64: add SMMU" [S19].
- Our candidate board's processor, the Zynq UltraScale+, also has an SMMU-500 [S20]. The existing driver may therefore fit it with little porting. So the work for qed8s is mainly the proof, not the driver.
- The roadmap has no IOMMU or SMMU item [S4], so qed8s should plan to do this work itself.

Options:

1. **Extend the proofs to the SMMU** (recommended). This keeps the design unchanged. It needs an SMMU model, kernel or VM manager support, and a proof that only the intended memory is mapped.
2. **Mediate DMA with a small proven component** that checks every address given to a device. This depends on the device and needs a proven component per device type.
3. **Assume correct SMMU setup at first**, and list that openly. This is acceptable for the prototype but not for the final claim.

### G2. Multicore

- seL4 names multicore SMP as an example of an unverified configuration [S5].
- The planned route is a multikernel, with a separate kernel instance per core. Its verification is scheduled to finish in Q3 2028 [S4].
- With a multikernel, memory is divided between the kernels, so a pod may be limited to one core or need extra design work. **To check:** can one pod VM span several kernel instances?

### G3. Microkit and MCS

- Microkit always uses the MCS kernel [S6].
- MCS verification at C level is complete for RISC-V and planned for AArch64 in Q3 2027 [S4]. The roadmap does not say when integrity and confidentiality proofs for MCS will follow.
- Microkit is built for static systems and allows at most 63 protection domains [S6]. qed8s creates and deletes pods at runtime from Phase 2 on, and needs a VMM for each pod.

Recommendation: use Microkit for the static Phase 1 prototype. For Phase 2, build the VM manager directly on seL4 and decide then between the non-MCS kernel (proven today) and MCS (better CPU time control, proofs later).

### G4. Hardware

- seL4's hardware page lists only development boards, single-board computers and emulation for Arm, and no server-class machine [S8].
- Proof support for new Arm platforms is becoming more automated: the roadmap says it is available for all Arm and RISC-V platforms, with the project finishing in Q3 2027 [S4]. A server port would still be needed first.

### G5. The confidentiality proof does not fit qed8s

Checked on 16 December 2026 in the proof sources [S16] and the original paper [S17]. seL4's top-level confidentiality theorem cannot be used for qed8s as it stands, for four reasons:

1. **Fixed policy.** The theorem uses one access policy, fixed from the first state on. The paper says that communication interfaces between partitions should be static, because changing them causes an information flow in both directions. Memory may be allocated and revoked dynamically only *inside* a partition. A subject may have `Control` only over itself, and holding untyped memory counts as `Control`. A VM manager that creates and destroys pods would therefore be in the same partition as all of them.
2. **No device interrupts.** The theorem requires that only the kernel's timer interrupt is active and that nobody holds interrupt capabilities. Drivers would have to poll.
3. **No virtual timer interrupt.** On AArch64, the same condition also requires the virtual timer and the virtual interrupt controller's maintenance interrupt to be inactive. Ordinary Linux guests rely on the virtual timer.
4. **Shared components merge the pods.** The policy rules are transitive: whoever reads memory that another subject writes may also learn what that subject can read. I applied the shared-memory rules to our design. With a crypto component or node VM that exchanges data with all pods in both directions, the policy allows every pod to learn about every other pod. The theorem would still be true, but would say nothing about separation between pods. A separate crypto component per pod does not help while the node VM is shared.

Reasons 1 to 3 are conditions stated in the sources. Reason 4 and the assessment below are my own analysis and should be confirmed by seL4 proof experts.

**Why interrupts are excluded, and a possible replacement.** An interrupt arrives from outside at any moment. If pod A's interrupt arrives while pod B runs, the kernel may stop one of B's longer kernel operations and continue it later, which B could notice. Proving that B learns nothing would need a model of who owns which interrupt and when it can arrive, so the 2013 proof allows only the kernel's own timer. This explanation is my reading of the paper [S17] and the kernel code.

The kernel code suggests that virtual machines already behave in a narrower way [S18]: a VM's virtual timer is switched off whenever the kernel switches away from that VM, its interrupt is delivered only to the running VM's own VMM, and maintenance interrupts are ignored when no VM is active. The functional proof models the virtual timer interrupt [S19]. Our own confidentiality proof could therefore replace "no interrupts" with **"only interrupts of the VM that is running"**, and prove that:

1. the kernel switches a VM's timer off on every switch away from it;
2. handling the interrupt changes only the running pod and its own VMM;
3. the VM manager keeps each VMM with its own VM (P2).

Device interrupts of the node VM remain. They arrive at any time, also while a pod runs. Either the node VM polls, or we show that they add no new flow between pods: the node VM can already influence pods through virtio, it sees only ciphertext, and timing is out of scope. We prefer the second option. This argument is our own and should be confirmed by seL4 proof experts.

**What can still be used:**

| seL4 result | Usable for qed8s? |
|---|---|
| Functional correctness | Yes. It does not depend on a fixed policy, so it covers creating and destroying pods |
| Integrity | Probably. It is stated for a single kernel call under the policy valid at that moment, and has a variant with interrupts. A pod holds no control over others, so its calls can be covered. Calls by the VM manager need their own proof |
| Confidentiality | Not directly. Parts of the proof may be reusable |

**Options:**

1. **Our own confidentiality proof** (recommended), on top of seL4's functional correctness and the proofs of the VM manager and crypto component. It states exactly what qed8s needs: a pod learns nothing about another pod except through approved channels. The Nitro Isolation Engine took a comparable route with its own confidentiality theorem [S14]. This is a major work item.
2. **Fixed pod slots,** created at boot, each with its own manager and fixed memory. This addresses reason 1, but not 2 to 4, and wastes memory and CPU time.
3. **Claim only integrity at first,** and list confidentiality between pods as not yet proven. This is acceptable for an intermediate release, not for the final goal.

### Other gaps

| Gap | Effect | Proposed handling |
|---|---|---|
| Boot code is not verified: about 1,200 lines are left out [S2] | The proof starts from an assumed correct initial state | List in `DESIGN.md` section 4.3; measured boot shows which code ran, not that it is correct |
| AArch64 binary correctness is not listed [S1] | The C compiler and linker are trusted | List as an assumption |
| Assembly, cache and TLB handling are assumed correct [S2] | Trusted kernel parts | List as an assumption |
| Timing channels are not covered [S2] | Already out of scope | None |

## 4. Effect on each statement

| Statement | Covered today on AARCH64? |
|---|---|
| P1 | **Partly.** Functional correctness applies. Integrity probably applies, for one core and without misbehaving DMA devices. Confidentiality does not apply to a system with dynamic pods (G5) |
| P2, P3 | Can build on P1, but depend on G1 for every device that uses DMA |
| P4 | **No.** Needs the SMMU work in G1 |
| P5–P7, O1–O11 | New work; not covered by seL4's proofs. They rely on P1 for their isolation |

## 5. Arm or x86

| | AArch64 | x86-64 |
|---|---|---|
| Proven kernel for VMs | Yes | No: VT-x is excluded, and no security proofs are listed |
| IOMMU in the proofs | No | No |
| Server hardware | Not on the supported list | Generic PC support (`PC99`) |
| Confidential pods | TDX and SEV-SNP do not exist on Arm. Arm CCA would be the equivalent and needs a separate study | TDX and SEV-SNP |
| Work needed for P1 | SMMU | VT-x model and proofs, integrity, confidentiality, IOMMU |

Choosing Arm means that the planned confidential pod step (T1–T7, A1–A3) either moves to Arm CCA or waits for an x86 version. On x86, statement A1 cannot currently rely on P1 as `DESIGN.md` says. The seL4 hardware page also mentions only Intel's VT-x and VT-d, so **AMD virtualization support must be checked** before planning SEV-SNP.

## 6. Candidate board

**Zynq UltraScale+ ZCU102** is the first candidate. It is on both the verified AARCH64 list [S1] and the Microkit platform list [S9]. Before buying one, confirm:

- that its SMMU covers the network and storage devices, and can be used from seL4;
- that it has enough memory for a node VM and two pod VMs;
- how measured boot would work, since a TPM may have to be added.

QEMU's Arm `virt` machine is useful for early development, but is not on the verified platform list.

## 7. AWS Graviton as a later server target

AWS offers AArch64 servers with its Graviton processors.

| Option | Can seL4 host pod VMs? |
|---|---|
| Normal Graviton instances | No. seL4 needs the CPU's virtualization features, and AWS's nested virtualization is not available on Graviton [S10] |
| Bare metal Graviton, such as `m7g.metal` (64 vCPUs) [S11] | Possible in principle: AWS's hypervisor does not run on these instances [S12] |

L4Re, another microkernel, documents running VMs on `m7g.metal` [S12], so a microkernel can host VMs there. For seL4, these points are open:

- **Port:** I found no seL4 port for Graviton. It would need to boot through UEFI and support the server's interrupt controller, SMMU, network and storage devices.
- **Proofs:** Graviton is not on the verified platform list [S1]. G1 and G2 apply unchanged, so a node on the proven single-core kernel would use one of the 64 cores.
- **Trust:** AWS controls the hardware and firmware. This fits the assumptions in `DESIGN.md` section 4.3, but a malicious cloud operator stays out of scope.
- **Attestation:** whether a bare metal instance offers a TPM or an equivalent for measured boot must be checked. P7 and O10 depend on it.

Proposed order: QEMU `virt` for development, ZCU102 as the first proven platform, then bare metal Graviton.

## 8. Comparison with the AWS Nitro Isolation Engine

The Nitro Isolation Engine (NIE) is the closest existing work found so far. It is a small Rust component beneath the AWS Nitro Hypervisor. It controls the stage 2 translation tables and isolates guest VMs from each other and from the hypervisor on Graviton5 instances [S13].

| | Nitro Isolation Engine | qed8s (planned) |
|---|---|---|
| Status | Built, with proofs; announced December 2025 [S13] | Design only |
| Isolation | Proven guest confidentiality and integrity [S14] | seL4 (P1) + VM manager (P2–P4) |
| Untrusted hypervisor part | The Nitro Hypervisor sits above NIE [S13] | VMMs and node VM sit above seL4 |
| Prover | Isabelle/HOL; Iris and Verus for concurrency primitives [S13] | Isabelle/HOL for seL4; Verus or Dafny for new parts |
| Proof size | About 330,000 lines of models and proofs (July 2026) [S14]; 260,000 in December 2025 [S13] | Not estimated |
| Devices | PCI device management listed as future proof work [S14] | Same gap: G1 |
| Orchestrator (who decides what runs) | Not mentioned in the sources | In scope: O1–O11 |
| Hardware | AWS Graviton5 | Chosen by the operator |

What this means for qed8s:

1. **The approach is realistic.** Proven VM isolation on Arm server hardware exists. The proof size also shows how much work it takes.
2. **Proven VM isolation alone is not unique.** The difference is the complete chain from the owner's signature through the orchestrator to the kernel, on hardware the operator chooses.
3. **Device handling is hard for everyone.** NIE's PCI proofs are also still to come, so G1 should be planned as a main work item.
4. **Its tools may be reusable.** AWS published its library for verifying Rust in Isabelle/HOL, AutoCorrode [S13]. Because seL4's proofs also use Isabelle/HOL, proving the VM manager and node agent there could make the end-to-end theorem (O8) easier than mixing provers. This should be evaluated before choosing Verus or Dafny.

The sources read do not say whether DMA and the SMMU are covered, what is assumed about compilers and side channels, or whether the NIE source and proofs are public. The AWS blog post [S15] could not be read.

## 9. Still to check

1. **Answered, see G5:** seL4's confidentiality theorem does not apply to pods created at runtime. This is a limit of what is proven, not a known weakness in seL4. Still to confirm with seL4 proof experts: reason 4, the use of the integrity theorem, and which parts of the confidentiality proof can be reused.
2. Can one pod use several cores in the multikernel design?
3. **Answered, see G1:** seL4 has an SMMUv2 driver, enabled only for the Jetson TX2 and not covered by the proofs. Still to check: whether it works on the ZCU102 as it is.
4. Will the integrity and confidentiality proofs be extended to MCS on AArch64, and when?
5. What would a port to bare metal Graviton involve, including SMMU and measured boot?
6. Can AutoCorrode be used for the VM manager and node agent, and combined with the seL4 proofs?
7. What do the NIE paper and AWS whitepaper say about DMA, assumptions and source availability?

## 10. Decisions

Decided on 16 December 2026:

1. AArch64 is the first platform.
2. G1 is closed by extending the proofs to the SMMU.
3. One core per node is acceptable for the first proven release.
4. G5 is closed with our own confidentiality proof, as the main result of the separation layer (`SPEC.md` section 8.3).

Progress on 19 December 2026: the confidentiality proof and P2 to P4 are proven in Isabelle on an abstract model of one node with pods, channels and devices created at runtime and DMA through the SMMU (`proofs/Node.thy`). Open for G1 and G5: proving that seL4, extended to the SMMU, and the VM manager implement that model, and interrupts (G5 reasons 2 and 3).

Still open: whether confidential pods move to Arm CCA or wait for x86.

## Sources

Read on 16 December 2026. The seL4 pages show no last-updated date. S7, S10 and S11 were seen only through search summaries, and S14 only as an abstract. S15 could not be read.

- [S1] [Verified configurations](https://docs.sel4.systems/projects/sel4/verified-configurations.html)
- [S2] [Proof assumptions](https://sel4.systems/Verification/assumptions.html)
- [S3] [Kernel configuration options](https://docs.sel4.systems/projects/sel4/configurations.html)
- [S4] [seL4 roadmap](https://sel4.systems/roadmap.html)
- [S5] [seL4 proofs](https://sel4.systems/Verification/proofs.html)
- [S6] [Microkit manual](https://docs.sel4.systems/projects/microkit/manual/latest/)
- [S7] [seL4 Summit 2023 talk on an SMMUv3 port](https://sel4.systems/Summit/2023/slides/day2-12-mao.pdf)
- [S8] [Supported hardware](https://docs.sel4.systems/Hardware/)
- [S9] [Microkit platforms](https://docs.sel4.systems/projects/microkit/platforms.html)
- [S10] [InfoQ: AWS EC2 nested virtualization](https://www.infoq.com/news/2026/03/aws-ec2-nested-virtualization/)
- [S11] [Amazon EC2 M7g instances](https://aws.amazon.com/ec2/instance-types/m7g/)
- [S12] [L4Re on AWS EC2](https://l4re.org/use-cases/aws-ec2/index.html)
- [S13] [Nitro Isolation Engine announcement, December 2025](https://lists.seas.upenn.edu/pipermail/types-announce/2025/012222.html)
- [S14] [Nitro Isolation Engine, ITP 2026 invited talk](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2026.1)
- [S15] [AWS Compute Blog on the Nitro Isolation Engine](https://aws.amazon.com/blogs/compute/aws-nitro-isolation-engine-formally-verifying-the-hypervisor-in-the-aws-nitro-system/)
- [S16] [seL4 proof sources, `proof/infoflow` and `proof/access-control`](https://github.com/seL4/l4v/tree/77d40fe8fefeea7b343b350b07a2133dcbb551f4/proof), version of 16 December 2026
- [S17] [seL4: from General Purpose to a Proof of Information Flow Enforcement (2013)](https://sel4.systems/Research/pdfs/sel4-from-general-purpose-to-proof-information-flow-enforcement.pdf)
- [S18] seL4 kernel source, version of 17 December 2026: [SMMUv2 driver](https://github.com/seL4/seL4/blob/6afa59fbcddffdb7029ab5559c10a0cad5caaa74/src/drivers/smmu/smmuv2.c), [configuration](https://github.com/seL4/seL4/blob/6afa59fbcddffdb7029ab5559c10a0cad5caaa74/src/arch/arm/config.cmake), [VCPU code](https://github.com/seL4/seL4/blob/6afa59fbcddffdb7029ab5559c10a0cad5caaa74/src/arch/arm/object/vcpu.c)
- [S19] seL4 proof model for AArch64, version of 17 December 2026: [SMMU placeholders](https://github.com/seL4/l4v/blob/77d40fe8fefeea7b343b350b07a2133dcbb551f4/spec/haskell/src/SEL4/Kernel/VSpace/AARCH64.hs), [virtual timer interrupt](https://github.com/seL4/l4v/blob/77d40fe8fefeea7b343b350b07a2133dcbb551f4/spec/machine/AARCH64/Platform.thy)
- [S20] [AMD Zynq UltraScale+ register reference (UG1087), SMMU-500 registers](https://docs.amd.com/r/en-US/ug1087-zynq-ultrascale-registers/SMMU_CB7_SCTLR-SMMU500-Register)
