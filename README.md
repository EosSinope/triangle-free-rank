# The minimum rank of a triangle-free matrix

**The minimum real rank is $n^{1/2+o(1)}$. This holds even with entries in $\{-1,0,1\}$ and all diagonal entries equal to one.**

This repository contains a Lean 4 proof and a [mathematical exposition](PROOF.md). The question comes from [MathOverflow 266531](https://mathoverflow.net/q/266531). The earlier [finite counterexample](https://github.com/lefttosolve2/open-math-agents/pull/272058) treats one order. The results here determine the exponent as the order tends to infinity.

## Statement

An $n\times n$ real matrix $A$ is admissible if its diagonal entries are nonzero and, for all indices, including repeated ones,

$$
A_{ij}A_{jk}A_{ki}\ne 0\quad\Longrightarrow\quad i=j=k.
$$

Let $f_{\mathbb R}(n)$ denote the least rank of an admissible matrix. Let $f_{\pm}(n)$ be the minimum with the extra restrictions on entries and diagonal stated above. Then

$$
\lim_{n\to\infty}\frac{\log f_{\mathbb R}(n)}{\log n}
=\lim_{n\to\infty}\frac{\log f_{\pm}(n)}{\log n}
=\frac12.
$$

In particular, for **every sufficiently large integer** $n$ there is an admissible signed matrix with $\operatorname{rank}(A)^3<n^2$. The limit leaves the subpolynomial factor undetermined.

## How to check it

The project pins Lean 4.33.1 and Mathlib in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker TriangleFreeRank
```

[Audit.lean](Audit.lean) displays the definitions, theorem types and axiom dependencies. The audited theorems use only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the project modules against their imports. No external solver or matrix data file is required.

## Finding a theorem

All theorems are in the namespace `TriangleFreeRank`.

| Lean file | Main declarations |
| --- | --- |
| [Basic](TriangleFreeRank/Basic.lean) | `Admissible`, `SignedAdmissible`, `rank_lower`, `Seed` |
| [Lift](TriangleFreeRank/Lift.lean) | `Seed.lift`, `Seed.restrict_power` |
| [Size](TriangleFreeRank/Size.lean) | `Seed.amplify` |
| [Efficiency](TriangleFreeRank/Efficiency.lean) | `sup_efficiencies`, `efficient_seed` |
| [Results](TriangleFreeRank/Results.lean) | `signed_limit`, `real_limit`, `signed_asymptotic`, `real_asymptotic`, `eventual_counterexamples` |

## Attribution

Published by [@UsernameUsername11](https://github.com/UsernameUsername11). The construction, mathematical argument, formalization and exposition were developed with OpenAI Codex (Astra). The earlier submission and the column-space argument adapted here are credited in [NOTICE](NOTICE). Formal verification establishes the stated mathematical implications. It does not establish historical priority or peer review.
