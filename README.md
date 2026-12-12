# BorceaLean

**Hristo Sendov, [Ao Shen](https://github.com/Leo579172) and [Mengxu Yuan](https://github.com/Mengxu3)**

A Lean 4 formalization of Borcea's first variance conjecture for complex polynomials of arbitrary degree, including a classification of equality cases, together with a stronger Gershgorin-type critical-point localization theorem for sufficiently large degrees.

**Verification status:** On December 12, 2026, independent full-source replays of v3.0.0 on macOS ARM64 and a Linux server each successfully verified all 1,051 project modules and passed the final theorem and transitive axiom audits. The v2.0.0 large-degree results were previously verified on both platforms. Further human mathematical review is ongoing.

## 1. Mathematical Results

Let $f$ be a complex polynomial of degree $n\geq 2$, with zeros $z_1,\ldots,z_n$ and critical points $w_1,\ldots,w_{n-1}$, counted with algebraic multiplicity.

The first variance of $f$ is defined by

$$
\sigma_1(f)=\min_{c\in\mathbb{C}}\frac{1}{n}\sum_{i=1}^{n}|z_i-c|.
$$

The directed Hausdorff distance from the zeros of $f$ to its critical points is

$$
h(f,f')=\max_{1\leq i\leq n}\min_{1\leq j\leq n-1}|z_i-w_j|.
$$

### Theorem A. Borcea's First Variance Conjecture

For every complex polynomial $f$ of degree $n\geq 2$,

$$
\boxed{h(f,f')\leq \sigma_1(f).}
$$

Equivalently, for every zero $a$ of $f$, there exists a critical point $w$ of $f$ such that

$$
|w-a|\leq \frac{1}{n}\sum_{i=1}^{n}|z_i-c|
$$

for every $c\in\mathbb{C}$.

The statement includes repeated roots, nonmonic polynomials, and polynomials of arbitrary degree.

### Theorem B. Classification of Equality Cases

Let $a$ be a zero of $f$ and suppose that $\sigma_1(f)>0$.

Then

$$
\min_{f'(w)=0}|w-a|=\sigma_1(f)
$$

if and only if one of the following conditions holds:

1. The zeros of $f$ are the vertices of a regular $n$-gon.
2. The zero $a$ is simple and all the remaining $n-1$ zeros coincide.

Equivalently, up to multiplication by a nonzero constant, the extremal polynomials have one of the forms

$$
f(z)=(z-b)^n-d,\qquad d\neq 0,
$$

or

$$
f(z)=(z-a)(z-b)^{n-1},\qquad a\neq b.
$$

For $n=2$, the two descriptions coincide. When $\sigma_1(f)=0$, all zeros coincide and equality holds at the common zero.

Theorems A and B are the principal results of v3.0.0 and have passed independent full-source Lean verification on both macOS ARM64 and Linux.

### Theorem C. A Stronger Critical-Point Localization Theorem

There exists an absolute integer $N\geq 2$ such that, for every complex polynomial $f$ of degree $n\geq N$, every target zero $z_i$, and every reference centre $c\in\mathbb{C}$, there exists a critical point $w$ of $f$ satisfying

$$
\boxed{
\left|w-\frac{(n-1)z_i+c}{n}\right|
\leq
\frac{1}{n}\sum_{j\neq i}|z_j-c|.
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

This Gershgorin-type localization theorem implies Theorem A for sufficiently large degrees by the triangle inequality.

The degree threshold is existential; no explicit numerical value is asserted.

Theorem C is established in the v2.0.0 formalization and is retained as an independent strengthening of the first variance inequality. Its extension to arbitrary degrees remains a subject of ongoing research.

## 2. Consequences

For $1\leq r<\infty$, define

$$
\sigma_r(f)=
\min_{c\in\mathbb{C}}
\left(\frac{1}{n}\sum_{i=1}^{n}|z_i-c|^r\right)^{1/r},
$$

and define

$$
\sigma_\infty(f)=\min_{c\in\mathbb{C}}\max_{1\leq i\leq n}|z_i-c|.
$$

By the monotonicity of power means,

$$
\sigma_1(f)\leq \sigma_r(f)\leq \sigma_\infty(f).
$$

Consequently, Theorem A implies the family of directed first-to-critical-root variance inequalities:

$$
\boxed{h(f,f')\leq \sigma_r(f),\qquad 1\leq r\leq\infty.}
$$

In particular, it implies Sendov's conjecture.

These consequences follow mathematically from Theorem A; they are not presented here as separately audited Lean declarations.

## 3. Releases

| Version | Mathematical results | Verification status |
|---|---|---|
| [v3.0.0](https://github.com/Mengxu3/BorceaLean/releases/tag/v3.0.0) | All-degree first variance inequality and complete equality classification | Independent macOS ARM64 and Linux replays passed |
| [v2.0.0](https://github.com/Mengxu3/BorceaLean/releases/tag/v2.0.0) | Large-degree first variance inequality and stronger Gershgorin-type localization theorem | Verified on macOS and Linux ARM64 |

### v3.0.0 — All-Degree Proof

Released on December 12, 2026.

This release contains:

- The mathematical manuscript.
- Complete Lean 4 proof sources.
- Exact computational certificates.
- Independent mathematical definitions and theorem statements.
- Verification scripts and axiom audit records.
- A paper-to-Lean proof map.

The complete original proof package is available as the **BorceaLean_v3.0.0.zip** attachment on the release page. Use this attachment rather than GitHub's automatically generated source archives, since the release tag predates the addition of the v3.0.0 source directory to the main branch.

**[Download v3.0.0](https://github.com/Mengxu3/BorceaLean/releases/tag/v3.0.0)**

### v2.0.0 — Large-Degree Theorems

This release contains the original formalization of the sufficiently large degree results, including the stronger Gershgorin-type localization theorem.

The original source code, release archive, SHA-256 checksum, and verification records are preserved.

**[Download v2.0.0](https://github.com/Mengxu3/BorceaLean/releases/tag/v2.0.0)**

## 4. Mathematical Manuscript

**Critical Points and the First Variance of Polynomial Zeros**

The all-degree proof combines analytic arguments with rigorous computer-assisted verification.

- [Mathematical manuscript (PDF)](BorceaLean_v3.0.0/manuscript/borcea-first-variance.pdf)
- [LaTeX source](BorceaLean_v3.0.0/manuscript/main.tex)
- [Paper-to-Lean proof map](BorceaLean_v3.0.0/manuscript/PROOF_MAP.md)
- [Independent reading guide](BorceaLean_v3.0.0/docs/READ_STATEMENTS.md)
- [Lean module index](BorceaLean_v3.0.0/docs/MODULES.md)

The manuscript is being prepared for further mathematical review and publication.

## 5. Proof Architecture

The two formal developments include:

- Affine normalization and geometric median arguments.
- Matrix compression and differentiators.
- Unitary Schur decomposition.
- Malamud–Pereira root-majorization estimates.
- Reciprocal products and complex integral identities.
- Complex logarithmic expansions and asymptotic estimates.
- Phase and modulus estimates for derivative products.
- Permanent identities and nonvanishing arguments.
- Critical-point localization.
- Exact interval and integer arithmetic.
- Certified finite-dimensional exclusion arguments.
- Classification of extremal configurations.

The all-degree proof combines several complementary analytic and computational arguments.

| Degree range | Principal method |
|---|---|
| 2–3 | Direct analytic arguments |
| 4 | Geometric reduction and certified finite verification |
| 5–6 | Reciprocal estimates and signed quadrature |
| 7–31 | Phase estimates, radius bounds, and certified exclusion |
| 32 and above | Uniform analytic estimates and finite arithmetic certificates |

The computational certificates are designed to be checked within the Lean formalization. The external search procedures used to generate these certificates are not required to be trusted.

## 6. Main Lean Statements

The public mathematical definitions and theorem statements are separated from the proof development.

### All-Degree Results — v3.0.0

The principal Lean propositions are defined in [Borcea/MainStatements.lean](BorceaLean_v3.0.0/Borcea/MainStatements.lean).

```lean
def FirstVariance : Prop :=
  ∀ p : Polynomial ℂ,
    2 ≤ p.natDegree →
    criticalHausdorff p ≤ sigmaOne p
```

An explicit formulation, independent of the project's variance and Hausdorff distance definitions, is:

```lean
def FirstVarianceExplicit : Prop :=
  ∀ (p : Polynomial ℂ), 2 ≤ p.natDegree →
    ∀ a : ℂ, p.eval a = 0 →
      ∃ w : ℂ, p.derivative.eval w = 0 ∧
        ∀ c : ℂ,
          ‖w - a‖ ≤
            (p.roots.map (fun z => ‖z - c‖)).sum /
              (p.natDegree : ℝ)
```

The principal proof declarations are available in [Borcea/Proofs.lean](BorceaLean_v3.0.0/Borcea/Proofs.lean).

| Lean theorem | Mathematical result |
|---|---|
| `Borcea.borcea_first_variance` | First variance inequality in all degrees |
| `Borcea.borcea_first_variance_explicit` | Explicit pointwise formulation |
| `Borcea.equality_at_root` | Complete equality classification |

### Large-Degree Results — v2.0.0

| Lean theorem | Mathematical result |
|---|---|
| `Borcea.eventuallyGC15` | Large-degree Gershgorin-type localization |
| `Borcea.eventuallyBorcea15` | Large-degree first variance inequality |
| `Borcea.large_degree_borcea15` | Expanded pointwise inequality |
| `Borcea.large_degree_polynomial_gc16` | Stronger localization theorem for arbitrary complex polynomials of sufficiently large degree |
| `Borcea.large_degree_polynomial_pointwise16` | Pointwise polynomial formulation |
| `Borcea.large_degree_first_variance16` | Intrinsic first variance theorem |
| `Borcea.large_degree_hausdorff_borcea16` | Directed Hausdorff distance formulation |
| `Borcea.large_degree_zero_variance16` | Zero-variance case |

In particular, Theorem C is formalized as:

```lean
theorem large_degree_polynomial_gc16 :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ p : Polynomial ℂ, N ≤ p.natDegree →
        ∀ a c : ℂ, p.eval a = 0 →
          ∃ w : ℂ, p.derivative.eval w = 0 ∧
            ‖(p.natDegree : ℂ) * w -
              ((p.natDegree - 1 : ℕ) : ℂ) * a - c‖ ≤
              ((p.roots.erase a).map
                (fun z => ‖z - c‖)).sum
```

See [Borcea/Step16.lean](BorceaLean_v2.0.0/Borcea/Step16.lean).

The definitions use root multisets to retain algebraic multiplicities and root sets to measure distances.

## 7. Formal Verification

Both versions use Lean 4.24.0 with Mathlib pinned to commit:

```text
f897ebcf72cd16f89ab4577d0c826cd14afaafc7
```

### v3.0.0

| Item | Count or status |
|---|---|
| Lean source files | 1,055 |
| Project modules in the replay | 1,051 |
| Lean source lines | Approximately 263,000 |
| Audited distribution files | 1,077 |
| Manuscript | 63 pages |
| Independent statement isolation check | Passed |
| SHA-256 integrity check | Passed |
| Project dependency check | Passed |
| Independent macOS ARM64 replay | Passed (December 12, 2026) |
| Final theorem statement checks | 3/3 passed |
| Declarations in audited dependency graph | 270,302 |
| Theorem entries (including auxiliaries) | 138,414 |
| `sorryAx` or additional mathematical axioms in audited dependency graph | None |
| Independent Linux server replay | Passed (December 12, 2026) |

The supplied verification records report successful checks of the three principal theorems using only the standard Lean axioms. See the [v3.0.0 verification report](BorceaLean_v3.0.0/verification/VERIFICATION.md) for the precise scope of these checks.

### v2.0.0

| Item | Status |
|---|---|
| Formal development | Through Step16 |
| Axiom audit records | 650 |
| Final theorem audits | 8/8 passed |
| Compilation errors | 0 |
| `sorryAx` dependencies in audited theorems | 0 |
| Additional mathematical axioms | 0 |
| macOS ARM64 | Verified |
| Linux ARM64 | Verified |

The verification records for both releases report that the audited final theorems depend only on the standard foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

The independent macOS ARM64 and Linux replays completed successfully on December 12, 2026, using Lean 4.24.0. Both reported:

```text
PASS 1051 modules, 270302 declarations, 138414 theorem entries (including auxiliaries)
Axioms in the full dependency graph [propext, Quot.sound, Classical.choice]
PASS source build and axiom audit for the all-degree theorem
```

The three principal theorem declarations and the geometric equality characterization `Borcea.first_variance_eq_iff_roots` were audited. Both independent replays reported the same declaration and theorem counts and the same allowed axioms. Human mathematical review remains ongoing.

## 8. Repository Structure

```text
BorceaLean/
├── BorceaLean_v2.0.0/
│   ├── Borcea/
│   │   ├── Core.lean
│   │   ├── Targets.lean
│   │   ├── Step2.lean
│   │   ├── ...
│   │   ├── Step15.lean
│   │   └── Step16.lean
│   ├── Borcea.lean
│   ├── FinalAudit16.lean
│   ├── lakefile.lean
│   ├── lake-manifest.json
│   └── lean-toolchain
│
├── BorceaLean_v3.0.0/
│   ├── Borcea/
│   │   ├── MainDefinitions.lean
│   │   ├── MainStatements.lean
│   │   ├── Proofs.lean
│   │   └── ...
│   ├── docs/
│   ├── manuscript/
│   ├── scripts/
│   ├── verification/
│   ├── Borcea.lean
│   ├── VerifyAll.lean
│   ├── VerifyMainDefinitions.lean
│   ├── VerifyManuscript.lean
│   ├── SHA256SUMS
│   ├── lakefile.lean
│   ├── lake-manifest.json
│   └── lean-toolchain
│
└── README.md
```

The two formal developments are maintained separately to preserve the original large-degree proof and the subsequent all-degree proof.

## 9. Reproducing the Verification

### Prerequisites

- Lean installed through [Elan](https://github.com/leanprover/elan).
- Git.
- Python 3.10 or later.
- Sufficient disk space and memory for Mathlib and the computational certificates.

Clone the repository:

```bash
git clone https://github.com/Mengxu3/BorceaLean.git
cd BorceaLean
```

### Verify v3.0.0

```bash
cd BorceaLean_v3.0.0

lake exe cache get
lake env python3 scripts/check_statement_isolation.py
lake env python3 -u scripts/verify.py --jobs 2 --resume .replay
```

The final command performs a complete project replay and the associated Lean checks.

The verification is computationally substantial. The `--resume` option allows the same command to be restarted after an interruption. Resume only from a locally generated replay directory. To reduce peak memory usage, replace `--jobs 2` with `--jobs 1`.

For ordinary Lake builds and direct theorem checks:

```bash
lake build Borcea
lake env lean VerifyMainDefinitions.lean
lake env lean VerifyManuscript.lean
lake env lean VerifyAll.lean
```

To check the distribution manifest and certificate statistics:

```bash
python3 scripts/verify.py --manifest
python3 scripts/test_dependency_checks.py
python3 scripts/count_certificates.py
```

The original release archive also contains a complete copy of the proof package.

### Verify v2.0.0

From the repository root:

```bash
cd BorceaLean_v2.0.0

lake exe cache get
lake build
lake env lean FinalAudit16.lean
```

Alternatively, the original source can be obtained directly from the [v2.0.0 release](https://github.com/Mengxu3/BorceaLean/releases/tag/v2.0.0).

## 10. Research History and Contributions

The project developed in two principal stages.

**Stage I — Large-Degree Results**

Mengxu Yuan developed the initial sufficiently large degree proof of Borcea's first variance conjecture through a stronger Gershgorin-type critical-point localization theorem, together with its Lean 4 formalization.

This development is preserved in v2.0.0.

**Stage II — All-Degree Results**

Ao Shen subsequently developed the computer-assisted proof covering arbitrary degrees and the complete classification of equality cases, together with the corresponding Lean formalization.

The all-degree development builds in part upon the earlier formalized mathematical infrastructure.

Mengxu Yuan contributed the preceding large-degree development, independent verification, repository integration, and public release of the proof artifacts.

Hristo Sendov has joined the project as a coauthor by agreement of the authors. The above account records the original development history; individual contributions to subsequent mathematical review and manuscript revisions will be documented as the work progresses.

The two developments are maintained together in this repository while preserving their individual mathematical scope and version histories.

## 11. AI Assistance

AI models, including OpenAI models, were used extensively in the mathematical research, development of proof arguments, search for computational certificates, Lean formalization, verification infrastructure, and manuscript preparation.

The mathematical claims are expressed as explicit Lean propositions, with the corresponding formal proofs and computational certificates included in the repository.

The formal verification is intended to establish the stated mathematical results independently of the correctness of AI-generated reasoning or external certificate-search procedures.

The authors are responsible for the final mathematical statements, interpretation, and presentation of the research.

Independent macOS and Linux replays have passed. Further external replication and human mathematical review are encouraged.

## 12. Current Status and Future Work

The repository contains formal proof developments for:

- Borcea's first variance conjecture in arbitrary degree.
- Complete classification of equality cases.
- A stronger Gershgorin-type localization theorem for sufficiently large degrees.

Ongoing work includes:

- Further external replication of v3.0.0 (independent macOS and Linux replays passed on December 12, 2026).
- Integration of the stronger large-degree localization theorem into the unified formal development.
- Further mathematical review and simplification of the proofs.
- Preparation of a revised manuscript for publication.
- Investigation of the stronger localization inequality in arbitrary degrees.

Historical releases will be preserved for reproducibility and citation.

## 13. Authors

- **Hristo Sendov** — Department of Mathematics, Western University
- **Ao Shen** — [GitHub (@Leo579172)](https://github.com/Leo579172)
- **Mengxu Yuan** — [GitHub (@Mengxu3)](https://github.com/Mengxu3)

## 14. Citation

When referring to the all-degree project and its formalization under the current authorship, please cite:

> Hristo Sendov, Ao Shen and Mengxu Yuan, *BorceaLean: A Lean 4 Formalization of Borcea's First Variance Conjecture*, version 3.0.0, 2026. https://github.com/Mengxu3/BorceaLean/releases/tag/v3.0.0

When referring specifically to the original large-degree proof or the stronger Gershgorin-type localization theorem, please cite:

> Mengxu Yuan, *BorceaLean: Large-Degree First Variance and Critical-Point Localization Theorems*, version 2.0.0, 2026. https://github.com/Mengxu3/BorceaLean/releases/tag/v2.0.0

## 15. References

- J. Borcea, *Maximal and inextensible polynomials and the geometry of the spectra of normal operators*.
- D. Khavinson, R. Pereira, M. Putinar, E. B. Saff, and S. Shimorin, [Borcea's variance conjectures on the critical points of polynomials](https://arxiv.org/abs/1010.5167).
- R. Pereira, *Differentiators and the geometry of polynomials*.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*.

Further references are included in the [mathematical manuscript](BorceaLean_v3.0.0/manuscript/borcea-first-variance.pdf).
