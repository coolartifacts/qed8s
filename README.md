# qed8s

**A container platform whose security is meant to be proven end to end.**
*Kubernetes, quod erat demonstrandum.*

> **Status: design draft.** No platform code is published yet, so nothing here is proven about code. What we publish is the design, its specification, and [proofs in Isabelle](docs/DESIGN-PROOFS.md) about the design: the rules of the control plane, and the separation of pods on an abstract model of one node. We publish this early because we want them to be challenged.
>
> **We are looking for contributors.** Introduce yourself or ask anything in the [forum](https://github.com/coolartifacts/qed8s/discussions).

## Why

On most container platforms, whoever controls the host controls every workload on it. The software that keeps workloads apart, such as the Linux kernel and the orchestrator, has millions of lines of code. That is far too much to prove correct.

qed8s takes a different route: **keep the parts that matter for security small, prove them, and treat everything else as potentially hostile.**

The goal is that workloads from different owners can share the same hardware, and that only the hardware and the owners' signing keys have to be trusted.

## Principles

- **Every pod is a virtual machine** on the [seL4](https://sel4.systems) microkernel. An owner may choose to let several of their own pods share one; pods of different owners never do.
- **Only owners decide** what runs, and who may connect to their networks and volumes. Each signature authorizes exactly one action. Even the owner of the cluster has no access to other owners' pods.
- **Untrusted parts stay untrusted.** Drivers, the scheduler and guest kernels may be compromised. By design, they can then hurt availability, but not isolation, integrity or confidentiality.
- **Pod content is never trusted.** We want to prove isolation and control around a pod, not what happens inside it.

## How it works

The drawings show the planned design.

### What runs on a node

Only the green parts have to be proven. The large Linux drivers run in a separate virtual machine, which is treated as hostile.

As a later step, **confidential pods** add memory encryption that also protects against the operator of the machine. They depend on additional firmware below seL4. We want to validate that firmware from its open source code: [TF-RMM](https://github.com/TF-RMM/tf-rmm) on Arm, or the [TDX Module](https://github.com/intel/confidential-computing.tdx.tdx-module) on Intel.

![Pod VMs and the driver VM run on top of the node agent, VM manager and crypto component, which run on the seL4 microkernel, the confidential computing firmware planned as a next step, and the hardware](docs/images/node.svg)

### From a signed request to a running pod

An owner signs a request. Each step checks it again or stays within what was signed.

![An owner's signed action passes through the API front end, replicated log, controllers, node agent and VM manager before a pod starts; the untrusted scheduler only proposes placements to a checker](docs/images/request.svg)

### How data stays protected

Pods work with readable data. Before any of it reaches the drivers, it is encrypted.

![Data is readable between the pod and the crypto component, and encrypted from there through the node VM to the disk or platform network](docs/images/data.svg)

The drawing shows the path for devices that cannot be divided. Where a disk or network device supports SR-IOV, each pod gets its own part of the device, so the driver VM is not on the path at all; it may only propose how the device is configured, and a small checker, to be proven, accepts or refuses. The device then does the encryption.

This covers volumes and platform networks. Traffic to outside networks must be protected by the pod itself, for example with TLS.

### How the proofs build on each other

Each layer exports a few statements. The layer above may use only those, never internal details, so that one layer can change without breaking the proofs above it.

![Seven proof layers, from hardware assumptions through kernel, separation, protected data, cluster state and node control to the end-to-end claim](docs/images/layers.svg)

## What we do not claim

- **Availability:** a compromised part can still delay or stop pods.
- **Side channels:** timing and cache effects are out of scope for now.
- **Hardware and firmware:** we assume that they work as documented.
- **Harmless pods:** a pod may contain malicious software, and can attack whatever its owner lets it connect to.

## Hardest open problems

1. **Device memory access (DMA).** seL4's proofs do not cover the IOMMU. Until that is closed, a compromised driver VM could get around the isolation.
2. **Confidentiality with pods created at runtime.** seL4's confidentiality proof covers static systems, so we need our own. It is proven on an abstract model; the link to the real kernel is open.
3. **Multicore.** seL4's verified configurations do not cover multicore, so we start with one core per node.

All open questions, and who could help with them, are listed in **[Open problems](docs/OPEN-PROBLEMS.md)**.

## Documents

| Document | Content |
|---|---|
| [Paper draft](paper/main.pdf) | The goal, the approach, the modules and proofs with their inputs and outputs, and the results so far |
| [Design](docs/DESIGN.md) | Architecture, threat model, statements to prove, scope and phases |
| [Specification](docs/SPEC.md) | First precise version of every statement, and how the proofs build on each other |
| [Design proofs](docs/DESIGN-PROOFS.md) | What is proven about the design so far, in plain words with drawings ([formal version](docs/DESIGN-PROOFS-FORMAL.md), [Isabelle theories](proofs/)) |
| [Open problems](docs/OPEN-PROBLEMS.md) | What is still unsolved, and where we need help |
| [Platform coverage](docs/platform-coverage.md) | Which existing seL4 proofs we can use, where the gaps are, and a comparison with the AWS Nitro Isolation Engine |

## Roadmap

| Phase | Goal | Status |
|---|---|---|
| 0 | Platform choice and initial specification | **In progress** |
| 1 | Prototype: a pod starts from a signed manifest | Next |
| 2 | Pods created and deleted on demand, with encrypted I/O | Planned |
| 3 | Several nodes run signed Deployments | Planned |
| 4–5 | Final specification and proofs | Planned |
| 6–7 | Hardening, then confidential pods | Planned |

We start on 64-bit Arm, first in the QEMU emulator and then on a development board.

## Contributors wanted

We are looking for people who would like to build this with us. Experience in any one of these areas helps:

- **Formal proofs:** Isabelle/HOL, the seL4 proofs, or verified Rust
- **Systems:** seL4, Microkit, virtual machine monitors, virtio, Arm SMMU
- **Distributed systems:** consensus, orchestration, Kubernetes
- **Security:** cryptographic protocols, attestation, attacking designs like this one

Pick a problem from [Open problems](docs/OPEN-PROBLEMS.md), or start with criticism: a wrong assumption, a statement that says less than it seems to, or an attack we missed. You don't need to be an expert to ask a good question.

- **Questions, ideas and introductions:** [forum](https://github.com/coolartifacts/qed8s/discussions)
- **Concrete errors:** [issues](https://github.com/coolartifacts/qed8s/issues)
- **How we work:** [CONTRIBUTING.md](CONTRIBUTING.md)

## License

Licensed under either the [Apache License 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option. This covers code, proofs, documents and drawings. Changes to seL4's own files stay under seL4's licenses.

qed8s is a project of Cool Artifacts SAS. It is not affiliated with or endorsed by the Kubernetes project, the CNCF or the seL4 Foundation.
