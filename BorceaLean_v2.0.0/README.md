# BorceaLean — stage 1

Based on the manuscript *Borcea's First Variance Conjecture: Quartics and Large Degrees* (Mengxu Yuan, draft supplied 2026-12-01).

**Status:** uncompiled Lean source draft. This environment does not have Lean/Lake and cannot resolve GitHub. None of the proof scripts has been kernel-checked. There are no intentionally admitted proofs, new axioms, or claimed proofs of open goals. A successful build and axiom audit are required before calling any result formally verified.

## Run locally (macOS)

Install Lean 4 using the official VS Code Lean extension (recommended if new to Lean): https://lean-lang.org/install/ . If `lake` is already installed, skip the installation. From the extracted `BorceaLean` directory:

```bash
lake --version
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib v4.24.0, a reproducible stable baseline, not a claim that this is the newest version. If using a different Mathlib release, change both version pins together. The audit should not show `sorryAx`. `propext`, `Classical.choice`, `Quot.sound` are ordinary Lean/Mathlib foundational axioms. If any declaration fails, send the entire error output and the toolchain version; do not silence the problem with `sorry`.

## Mathematical design

`m` = degree minus one. A labelled polynomial is `(X - C a) * ∏ i : Fin m, (X - C (y i))`. A critical point is a zero of its actual Mathlib polynomial derivative, not an abstract relation. Repetitions in the tuple count multiplicity.

The scaled all-centres witness formulation of Borcea is equivalent mathematically to the first-variance conjecture: if it holds at all centres it holds at a minimizing centre; conversely the minimum bound implies the bound at any centre. Formalizing existence of a minimizing centre and equivalence to the `sInf`/Hausdorff formulation is still a separate task. This draft does not claim that equivalence is kernel-checked. The degree of the tuple polynomial and factorization of arbitrary monic polynomials over ℂ also need formal bridge lemmas.

## Dependency order

| Manuscript | Lean target / implementation | Status |
|---|---|---|
| §1, strengthened conjecture | `GershgorinAt`, `GCdegree`, `FullGC` | definition |
| §1, first variance | `BorceaAt`, `BorceaDegree`, `FullBorcea` | definition |
| §1, large-degree implication | `gershgorinAt_implies_borceaAt`, `eventuallyGC_implies_eventuallyBorcea` | proof scripts, uncompiled |
| §2, degree 2 | `quadratic_midpoint`, `gcDegree_quadratic` | proof scripts, uncompiled |
| §5.2, reciprocal factors | `reciprocal_factor`, `reciprocal_product` | proof scripts, uncompiled |
| §5, unbounded degree reduction | `eventuallyGC_iff_not_unbounded` | proof script, uncompiled |
| §5, normalization and balance | compactness, normalization, subgradients, Schur weights | not implemented |
| §5.2, endpoint lemma | complex integrals, logarithm expansion, Gaussian transform, uniform domination | not implemented |
| §5.3–5.4 | weak limits, rigidity, stability with errors proportional to V | not implemented |
| §5.5–5.6 | intermediate/small-scale exclusions, local inverse and Rouché count | not implemented |
| §5.7 | permanent nonvanishing and strict boundary, local polynomial limit, Schur test | goal declaration only (`LocalPolynomialGoal`); proof not implemented |
| §5 conclusion | `LargeDegreeGoal` | goal declaration only |
| §10 quartic / certificate | `QuarticGoal`; equality cases and arithmetic certificate | goal declaration only; certificate not rerun |
| all degrees | `FullBorcea` | open goal |

Next: compile this project, add the polynomial factorization/degree bridge, then verify the product-at-target identity, the geometric median existence lemma, and the quadratic polarization lemma. The large-degree analytic argument requires several independent formal developments; do not put a `sorry` inside an apparent final theorem.
