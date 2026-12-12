# Critical points and the first variance of polynomial zeros

*Project 0 · Prepared for Leo Ao Shen*

[Paper (PDF)](manuscript/borcea-first-variance.pdf) · [Definitions](Borcea/MainDefinitions.lean) · [Main statements](Borcea/MainStatements.lean) · [Proofs in Lean](Borcea/Proofs.lean) · [Paper-to-Lean proof map](manuscript/PROOF_MAP.md) · [Independent reading guide](docs/READ_STATEMENTS.md)

This repository contains a computer-assisted proof of Borcea's first variance inequality in every degree and a classification of equality at a specified zero. Both results are formalized in Lean 4.

## Main results

Let $p$ be a complex polynomial of degree $n\ge 2$. List its zeros $b_1,\ldots,b_n$ with multiplicity. For a zero $a$ of $p$, put

$$
d_a=\min_{p'(w)=0}|w-a|,\qquad
\sigma_1(p)=\min_{c\in\mathbb C}\frac1n\sum_{i=1}^n |b_i-c|.
$$

A minimizing centre $c$ is called a geometric median.

**Theorem A (first variance).** Every zero $a$ satisfies

$$
d_a\le \sigma_1(p).
$$

Equivalently, the directed Hausdorff distance from the zeros of $p$ to those of $p'$ is at most $\sigma_1(p)$. The direction matters. The explicit Lean statement gives one critical point for each $a$ that works simultaneously for every centre $c$.

**Theorem B (equality at a specified zero).** If $\sigma_1(p)>0$, equality at $a$ holds exactly in the following cases.

1. The zeros are the vertices of a regular $n$-gon and $a$ is any vertex.
2. The zero $a$ is simple and all $n-1$ other zeros coincide.

For $n=2$ these descriptions agree. When $\sigma_1(p)=0$, all zeros coincide and $d_a=0$.

For instance, $z^n-1$ gives equality at every zero. For $z^{n-1}(z-1)$ with $n>2$, the median is zero and the first variance is $1/n$. The critical point $(n-1)/n$ gives equality at $1$. The repeated zero $0$ is itself critical, so the inequality there is strict.

## Background

Khavinson, Pereira, Putinar, Saff and Shimorin formulate the variance conjectures in [Borcea's variance conjectures on the critical points of polynomials](https://arxiv.org/abs/1010.5167). Theorem A is the case $r=1$ of their Conjecture 1. For each fixed centre the power means of the distances increase with the exponent. Minimizing over the centre therefore gives the bounds for every $1\le r\le\infty$. The case of the maximum distance gives Sendov's bound for a polynomial with all its roots in the closed unit disk. Section 1 of the paper gives the argument and the equality cases for $r>1$.

## Proof in brief

Assume $d_a\ge\sigma_1(p)$. After the elementary equality cases have been separated, translate a median to zero, scale the variance to one and rotate $a$ onto the positive real axis. If $\zeta_j$ range over the critical points, the reciprocals $q_j=1/(a-\zeta_j)$ lie in the closed unit disk. The identity

$$
\frac{p'(a-y)}{p'(a)}=\prod_{j=1}^{n-1}(1-yq_j)
$$

lets us compare an integral along the segment from $a$ towards the median with an upper bound on the polynomial at the endpoint. A contradiction for every remaining configuration proves the bound and the necessity of the equality cases together.

| Degree | Main step | Paper |
|---|---|---|
| $2,3$ | Direct comparison and equality | §§1, 3 |
| $4$ | A bisector projection reduces the remaining test to two radii | §§2–3 |
| $5,6$ | A bound on the reciprocal mean and signed quadrature | §§2–3, 5–7 |
| $7$ through $31$ | Exclude large mean and large radius, then bound phase and quadrature error | §§2, 4–7 |
| $32$ and above | Integrate by parts and separate three ranges of the selected radius | §§2, 4, 8–11 |

The proof uses finite checks even in the argument uniform in large degrees. The mathematical estimates reduce these checks to integer inequalities. Lean proves why each test suffices and checks the actual data by kernel reduction. The search that produced the data need not be trusted or repeated.

## Discussion of the Lean formalization

Read the first two files in order to examine the complete mathematical statement independently of its proof.

| File | Contents | Direct project dependencies |
|---|---|---|
| [MainDefinitions.lean](Borcea/MainDefinitions.lean) | All seven definitions used by the public statements, including multiplicities and the direction of distance | None. Imports only three Mathlib modules. |
| [MainStatements.lean](Borcea/MainStatements.lean) | `FirstVariance`, `FirstVarianceExplicit` and `EqualityAtRoot` as propositions | `MainDefinitions` alone |
| [Proofs.lean](Borcea/Proofs.lean) | `borcea_first_variance`, `borcea_first_variance_explicit` and `equality_at_root` | `MainStatements`, `AllDegrees` and `Pointwise` |
| [Consequences.lean](Borcea/Consequences.lean) | Pointwise bounds and the geometric equality statement for root multisets | `Proofs`, `From32`, `EqualityZero`, `CoincidentOthers`, `RegularPolygon` |

All names in the table belong to the namespace `Borcea`. The proof of [`Residual.impossible`](Borcea/AllDegrees.lean) is the short junction of all degree ranges. The [module index](docs/MODULES.md) gives direct links to the sources, including the finite data. The [proof map](manuscript/PROOF_MAP.md) explains the main reductions, which lemmas check the computations, and how the written and formal proofs differ.

## Build and check

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The toolchain and the Mathlib commit are pinned. Run the following commands from the repository root. The first checks need only Python and its standard library.

```sh
python3 scripts/verify.py --manifest
python3 scripts/test_dependency_checks.py
python3 scripts/count_certificates.py
```

To check the two public files in isolation, fetch the dependency cache and run

```sh
lake exe cache get
lake env python3 scripts/check_statement_isolation.py
```

To rebuild every project module in a temporary directory and run all three Lean checks, use

```sh
lake env python3 scripts/verify.py --jobs 2
```

A complete replay is computationally substantial. For an interruptible build, use `lake env python3 scripts/verify.py --jobs 2 --resume .replay`. Rerun the identical command after an interruption. Use only a cache you created locally. Use one job to reduce peak memory. The default replay ignores earlier project builds.

For ordinary development in an editor, build in the Lake directory and run the checks individually.

```sh
lake build Borcea
lake env lean VerifyMainDefinitions.lean
lake env lean VerifyManuscript.lean
lake env lean VerifyAll.lean
```

See the [verification record](verification/VERIFICATION.md) for the scope and results of the local checks. The [GitHub workflow](.github/workflows/lean.yml) requests a clean project replay. After intentional changes to tracked distribution files, run `python3 scripts/update_checksums.py` and commit [SHA256SUMS](SHA256SUMS) with those changes. The option `--check` verifies the recorded hashes without rewriting them.

## Manuscript and references

The [LaTeX source](manuscript/main.tex) contains the bibliography. With a standard TeX Live installation, run the following command in the manuscript directory.

```sh
latexmk -pdf -jobname=borcea-first-variance main.tex
```

Section 1 gives the mathematical background, including the compression and disk coincidence arguments. Section 12 explains how a finite inequality becomes a Lean proof. The [references in the paper](manuscript/main.tex) include Pereira on differentiators, Rahman and Schmeisser on polynomial geometry, and [Tao's discussion of Sendov's conjecture](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/).

## AI contributions and formal verification

OpenAI models assisted with mathematical arguments, certificate search, the Lean formalization, and the writing. Lean checks the stated theorems and their dependencies. The historical discussion, the power-mean corollary for other exponents, and the correspondence between the exposition and the formal statements are for the reader to assess. The audit allows only `propext`, `Classical.choice` and `Quot.sound`.
