# Reading the theorem statements independently

[Overview](../README.md) · [Paper](../manuscript/borcea-first-variance.pdf) · [Proof map](../manuscript/PROOF_MAP.md) · [Verification](../verification/VERIFICATION.md)

## The complete interface

Open [MainDefinitions.lean](../Borcea/MainDefinitions.lean) followed by [MainStatements.lean](../Borcea/MainStatements.lean). These files suffice to read all three propositions. Nothing from the analytic reductions or the numerical certificates enters them.

The first file imports only `Mathlib.Analysis.Complex.Basic`, `Mathlib.Algebra.Polynomial.Roots`, and `Mathlib.Algebra.Polynomial.Derivative`. The second file imports only the first. The outer namespace is `Borcea`. The independent statements are definitions of type `Prop`, Lean's type of propositions. Declaring such a definition gives a name to a formula. The proof terms are separate theorems in [Proofs.lean](../Borcea/Proofs.lean).

If you want to inspect just one formula, read `FirstVarianceExplicit`. Its body uses only Mathlib and Lean vocabulary.

## Dictionary

Let $p\in\mathbb C[X]$ have degree $n\ge2$, and let $b_1,\ldots,b_n$ be its full list of zeros. For an auxiliary polynomial $q$ write $Z(q)$ for the set of its zeros.

| Lean expression | Mathematical meaning |
|---|---|
| `p.natDegree` | $n$, the actual degree. The assumption excludes the zero polynomial and constants. |
| `p.roots` | Multiset of roots. A zero of order $k$ contributes $k$ copies. |
| `p.derivative.eval w = 0` | $p'(w)=0$. |
| `rootBudget p c` | $\sum_i\lvert b_i-c\rvert$. |
| `rootMean p c` | The sum divided by $n$, coerced to a real number. |
| `sigmaOne p` | Infimum of `rootMean p c` over all $c\in\mathbb C$. |
| `rootSet q` | $Z(q)$ for nonzero $q$. Repetition makes no difference to membership. |
| `rootDistance q a` | $\inf_{w\in Z(q)}\lvert w-a\rvert$. |
| `directedHausdorff p q` | $\sup_{a\in Z(p)}\inf_{w\in Z(q)}\lvert w-a\rvert$. |
| `criticalHausdorff p` | The preceding expression with $q=p'$. |

All extrema used here are attained. Both root sets are nonempty and finite by the degree hypothesis and the fundamental theorem of algebra. For the centre, the objective is continuous and bounded below by $\lvert c\rvert-\max_i\lvert b_i\rvert$, so a sufficiently large closed disk suffices. See [PolynomialRoots.lean](../Borcea/PolynomialRoots.lean) for `sigmaOne_attained16`, `rootDistance_attained16` and `directedHausdorff_attained16`. The suffix in these internal lemma names is historical and imposes no degree restriction.

## Theorem A

`FirstVariance` says that the maximum of the nearest-critical-point distances is at most the first variance. In `FirstVarianceExplicit` the order of the quantifiers is

$$
\forall p,\quad n\ge2\ \Longrightarrow\
\forall a,\quad p(a)=0\ \Longrightarrow\
\exists w,\quad p'(w)=0\ \land\
\forall c,\quad |w-a|\le\frac1n\sum_i|b_i-c|.
$$

Choose a nearest critical point for the given $a$. Its distance is bounded by the maximum, which the theorem bounds by the infimum over $c$. In particular this same $w$ works for every $c$. Conversely, evaluate the explicit inequality at a minimizing centre and take the maximum over $a$. No regularity, distinctness, monicity, prescribed disk or location of a median is assumed.

## Theorem B

`EqualityAtRoot` uses `C` for the constant-polynomial embedding and `X` for the variable. Write $A$ for `p.leadingCoeff`, which is nonzero. Once $p(a)=0$ is fixed, the two alternatives are

$$
p(X)=A\big((X-b)^n-c\big)
\quad\text{or}\quad
p(X)=A(X-a)(X-d)^{n-1}.
$$

In the first case $c=(a-b)^n$. For $c\ne0$ the roots are $b+(a-b)u$ with $u^n=1$. In the second case $d\ne a$ means that $a$ occurs exactly once. If $c=0$ or $d=a$ the polynomial is a pure power up to the factor $A$. This case has first variance zero and is included in the statement.

[Consequences.lean](../Borcea/Consequences.lean) supplies `first_variance_eq_iff_of_pos` with the nondegeneracy hypotheses made explicit, and `first_variance_eq_iff_roots` in the language of root multisets. To see why the selected root matters, take $X^2(X-1)$. Equality holds at $1$ but fails at $0$.

## Check these claims

From the project root, after installing the pinned dependencies, run

```sh
lake env python3 scripts/check_statement_isolation.py
```

The script copies the two files, the toolchain specification and [VerifyMainDefinitions.lean](../VerifyMainDefinitions.lean) to a temporary directory. It removes project build paths, compiles both files there and checks which project modules were imported. The [recorded output](../verification/statement-isolation.log) includes the formulas Lean printed.

After building the project, `lake env lean VerifyManuscript.lean` compares the type of each exported theorem to its exact named proposition. `lake env lean VerifyAll.lean` checks the dependencies of every project declaration. See the [proof map](../manuscript/PROOF_MAP.md) to follow a proof beyond its statement.
