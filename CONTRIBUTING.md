# Contributing to qed8s

Thank you for taking a look. The project is at the design stage, so review matters more than code.

## What helps most

- **Working on an open problem:** see [docs/OPEN-PROBLEMS.md](docs/OPEN-PROBLEMS.md).

- **Errors in the specification:** a statement that is wrong, too weak, or impossible to prove.
- **Missing attacks:** something an attacker in the threat model could do that no statement rules out.
- **Experience with seL4 proofs:** what can be reused, and what will be harder than we think.

For questions, ideas and introductions, use the [forum](https://github.com/coolartifacts/qed8s/discussions). For a concrete error, please open an issue and name the statement or section, for example "O9" or "SPEC.md section 5.2".

## Rules for changes

- Every security-relevant behaviour needs a statement in `docs/DESIGN.md` and `docs/SPEC.md` before it is implemented.
- Keep proven components small. If one grows, explain why the logic cannot move to an untrusted part with a proven checker.
- No proof may depend on an untrusted component or on what runs inside a pod.
- Say clearly what is proven, what is planned and what is assumed.

## Licensing

Unless you state otherwise, your contributions are licensed under Apache-2.0 or MIT, at the user's option, like the project itself. Changes to files from seL4 or its proofs stay under their original license, usually GPL-2.0.

Please sign off your commits with `git commit -s`. This confirms the [Developer Certificate of Origin](https://developercertificate.org), which says that you have the right to submit the work.
