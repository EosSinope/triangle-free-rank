# The minimum rank of a triangle-free matrix

How small can the rank of a real matrix be if the diagonal is nonzero and the off-diagonal support contains no directed cycles of length two or three? The minimum is **$n^{1/2+o(1)}$** for matrices of order $n$. The same exponent holds when all entries are $0,1,-1$ and the diagonal is fixed to $1$.

[Mathematical proof](PROOF.md) · [Lean statements](Audit.lean) · [Original question](https://mathoverflow.net/q/266531)

## Result

Let $g(n)$ be the minimum rank over real matrices $A$ of order $n$ satisfying $A_{ii}\ne 0$ and

$$
A_{ij}A_{jk}A_{ki}\ne 0 \quad\Longrightarrow\quad i=j=k .
$$

The indices may repeat. Setting $k=i$ rules out a pair of opposite off-diagonal entries that are both nonzero. Let $f(n)$ denote the minimum with the additional signed-entry and unit-diagonal restrictions above.

For every $\varepsilon>0$ and all sufficiently large $n$,

$$
\sqrt{n}\le g(n)\le f(n)\le n^{1/2+\varepsilon}.
$$

In particular, the proposed lower bound $\operatorname{rank}(A)\ge n^{2/3}$ fails at **every sufficiently large order**. The result determines the exponent. Whether a constant times $\sqrt{n}$ suffices remains unresolved by this proof.

## Verify the proof

Install [elan](https://github.com/leanprover/elan), Git and Bash. From a terminal where `lake` is available, run

```sh
git clone https://github.com/EosSinope/triangle-free-rank.git
cd triangle-free-rank
bash verify.sh
```

[The script](verify.sh) downloads cached dependencies for the imported Mathlib modules, builds with [Lean 4.33.1](lean-toolchain) and the [pinned packages](lake-manifest.json), runs the audit and replays the six project modules with Lean's `leanchecker`. With the dependencies already built, use `bash verify.sh --skip-cache` to skip the cache download.

[Audit.lean](Audit.lean) restates both minima using explicit matrix entries and checks that the library proves both limits and the counterexamples. It rejects any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound` for the declarations it lists, including any use of `sorry`. No external solver or matrix data file is required.

## Guide to the formalization

| Mathematical step | Lean declaration |
| --- | --- |
| Square-root lower bound | [`rank_lower`](TriangleFreeRank/Basic.lean#L67) |
| Lift a signed matrix to a larger one | [`Seed.lift`](TriangleFreeRank/Lift.lean#L365) |
| Bound the rank of the lifted matrix | [`Seed.amplify`](TriangleFreeRank/Size.lean#L68) |
| Optimize the logarithmic exponent | [`sup_efficiencies`](TriangleFreeRank/Efficiency.lean#L91) |
| Pass to all orders | [`signed_limit`, `real_limit`](TriangleFreeRank/Results.lean#L102-L108) |
| Obtain counterexamples to the proposed bound | [`eventual_counterexamples`](TriangleFreeRank/Results.lean#L134) |

## Scope and credit

[Left to Solve PR #272058](https://github.com/lefttosolve2/open-math-agents/pull/272058) gives a counterexample at a single order. This repository proves the asymptotic result independently of that submission. The formal check covers the stated mathematics. Historical priority and peer review are separate questions.

[Eos Sinope](https://github.com/EosSinope) is a pseudonym. OpenAI Codex (Astra) was used to develop the construction, proof, Lean code and exposition. See [NOTICE](NOTICE) for contributions and adapted material, [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the Apache 2.0 terms.

For a correction, [open an issue](https://github.com/EosSinope/triangle-free-rank/issues/new) with the relevant statement or declaration, the commit and a reference or a minimal example.
