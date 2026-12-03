# BorceaLean

A Lean 4 formalization of Borcea's first variance conjecture
for sufficiently large degrees, together with a stronger
inequality locating critical points of complex polynomials.

## 1. Mathematical Results

Let $f$ be a complex polynomial of degree $n \geq 2$,
with zeros $z_1,\ldots,z_n$ and critical points
$w_1,\ldots,w_{n-1}$, counted with algebraic multiplicity.

The first variance of $f$ is defined by

$$
\sigma_1(f)=\min_{c\in\mathbb{C}}
\frac{1}{n}\sum_{i=1}^{n}|z_i-c|.
$$

The directed Hausdorff distance from the zeros of $f$
to its critical points is

$$
h(f,f')=\max_{1\leq i\leq n}
\min_{1\leq j\leq n-1}|z_i-w_j|.
$$

### Theorem 1. Borcea's First Variance Conjecture for Large Degrees

There exists an absolute integer $N\geq 2$ such that
every complex polynomial $f$ of degree $n\geq N$
satisfies

$$
\boxed{h(f,f')\leq \sigma_1(f).}
$$

### Theorem 2. A Stronger Critical-Point Localization Theorem

There exists an absolute integer $N\geq 2$ such that,
for every complex polynomial $f$ of degree $n\geq N$,
every target zero $z_i$, and every reference centre
$c\in\mathbb{C}$, there exists a critical point $w$
of $f$ satisfying

$$
\boxed{
\left|w-\frac{(n-1)z_i+c}{n}\right|
\leq \frac{1}{n}\sum_{j\neq i}|z_j-c|.
}
$$

Equivalently, the closed disc centred at

$$
\frac{(n-1)z_i+c}{n}
$$

with radius

$$
\frac{1}{n}\sum_{j\neq i}|z_j-c|
$$

contains at least one critical point of $f$.

This Gershgorin-type localization theorem implies
Theorem 1 by the triangle inequality.

Both theorems have been formally verified in Lean 4.
No explicit degree threshold is obtained.

## 2. Formalization

The formal development includes:

- Affine normalization of hypothetical counterexamples.
- Matrix compression and differentiators.
- Unitary Schur decomposition and root-majorization estimates.
- Reciprocal integrals with moving endpoints.
- Complex logarithmic expansions and asymptotic estimates.
- Compactness arguments excluding four asymptotic scales.
- Permanent identities and nonvanishing theorems.
- Local polynomial limits and critical-point localization.
- Intrinsic definitions of first variance and directed
  Hausdorff distance using Mathlib's complex polynomials.

The formalization follows the main mathematical architecture
of the accompanying manuscript. Some arguments are reorganized
or replaced by alternative proofs suitable for formal verification.

In particular, the required permanent nonvanishing result
is proved directly within the formal development, rather
than introduced as an external axiom.

## 3. Main Lean Theorems

The principal results are:

| Lean theorem | Mathematical statement |
|---|---|
| `Borcea.eventuallyGC15` | Large-degree critical-point localization |
| `Borcea.eventuallyBorcea15` | Large-degree first variance bound |
| `Borcea.large_degree_borcea15` | Expanded pointwise first variance bound |
| `Borcea.large_degree_polynomial_gc16` | Localization theorem for arbitrary complex polynomials |
| `Borcea.large_degree_polynomial_pointwise16` | Pointwise polynomial formulation |
| `Borcea.large_degree_first_variance16` | Intrinsic first variance theorem |
| `Borcea.large_degree_hausdorff_borcea16` | Directed Hausdorff distance formulation |
| `Borcea.large_degree_zero_variance16` | Zero-variance degenerate case |

The final intrinsic formulation of Borcea's first variance
theorem is:

```lean
theorem large_degree_first_variance16 :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ p : Polynomial ℂ, N ≤ p.natDegree →
        criticalHausdorff16 p ≤ sigmaOne16 p
```

The definitions use root multisets to retain algebraic
multiplicities and root sets to measure distances.

Repeated roots and nonmonic polynomials are included.

## 4. Verification

| Item | Status |
|---|---|
| Release | v2.0.0 |
| Lean version | 4.24.0 |
| Formal development | Step1–16 |
| Axiom audit records | 650 |
| Final theorem audits | 8/8 passed |
| Compilation errors | 0 |
| sorryAx dependencies in audited theorems | 0 |
| Additional axioms in audited theorems | 0 |
| macOS ARM64 | Verified |
| Ubuntu Linux ARM64 | Verified |

Mathlib is pinned to commit:

`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`

All eight final theorems depend only on the standard
Lean axioms:

```text
propext
Classical.choice
Quot.sound
```

The verification logs are included in the proof artifact.

## 5. Repository Structure

```text
BorceaLean_v2.0.0/
├── Borcea/
│   ├── Core.lean
│   ├── Targets.lean
│   ├── Step2.lean
│   ├── ...
│   ├── Step15.lean
│   └── Step16.lean
├── Borcea.lean
├── FinalAudit16.lean
├── lakefile.lean
├── lake-manifest.json
├── lean-toolchain
├── README.md
└── Verification logs
```

## 6. Reproducing the Verification

Install Lean through Elan, then clone the repository:

```bash
git clone https://github.com/Mengxu3/BorceaLean.git
cd BorceaLean
git checkout v2.0.0
cd BorceaLean_v2.0.0

lake exe cache get
lake build
lake env lean FinalAudit16.lean
```

The pinned toolchain and dependency configuration ensure
that the same Lean and Mathlib versions are used.

## 7. Scope and Current Status

The formalization establishes Borcea's first variance
conjecture and the stronger critical-point localization
theorem for sufficiently large degrees.

The degree threshold is existential, and no explicit
numerical value is currently obtained.

The conjecture for arbitrary degrees remains an open
problem addressed by ongoing research.

The formalization does not claim to verify every
additional result in the accompanying manuscript.

## 8. Release

[BorceaLean v2.0.0](../../releases/tag/v2.0.0)

The release includes the complete source archive and
its SHA-256 checksum for reproducibility.

## 9. Author

**Mengxu Yuan**

Department of Mathematics  
Western University  
London, Ontario, Canada

- [Personal website](https://mengxu3.github.io/)
- [ORCID](https://orcid.org/0009-0002-5166-183X)

## 10. Manuscript

The accompanying mathematical manuscript is currently
being prepared for publication.

A reference to the preprint will be added when available.
