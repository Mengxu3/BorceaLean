# Verification record

[Project overview](../README.md) · [Mathematical statements](../Borcea/MainStatements.lean) · [Proof map](../manuscript/PROOF_MAP.md)

## What was checked

Local verification for the 12 December 2026 revision used Lean 4.24.0 on Linux x86-64, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, with Mathlib pinned to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json) are included.

| Question | Check | Recorded result |
|---|---|---|
| Can the mathematical interface stand alone? | [check_statement_isolation.py](../scripts/check_statement_isolation.py) and [VerifyMainDefinitions.lean](../VerifyMainDefinitions.lean) | [Passed](statement-isolation.log). The only imported project modules were `Borcea.MainDefinitions` and `Borcea.MainStatements`. |
| Are the exact named propositions proved? | [VerifyManuscript.lean](../VerifyManuscript.lean) checks the theorem constants and compares their types to the named propositions. | [All three passed](manuscript.log). The log also prints the explicit witness and root-multiset results. |
| Does the combined proof rely on additional axioms? | [VerifyAll.lean](../VerifyAll.lean) traverses dependencies from all project declarations, including private and generated ones. | [Full audit](axiom-audit.log). The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. |
| Are there orphan project modules? | [check_dependencies.py](../scripts/check_dependencies.py) walks the imports from [Borcea.lean](../Borcea.lean). Lean independently checks the imported module names against the source directory. | All 1,050 component files are reachable. The entry point brings the total to 1,051 modules. |
| Are the descriptive counts reproducible? | [count_certificates.py](../scripts/count_certificates.py) repeats the quartic subdivision and reads the finite data for degrees 5–31. | The output agrees with [counts.txt](counts.txt). These counts serve as cross-checks only. |

The local build was incremental. Of the 1,050 component modules, 451 were compiled during the revision, including all the reorganized batches and the reduced support tables. For the other 599, the source files were compared byte for byte with the previously checked project and its build tree. Lean then compiled the entry point and checked the combined environment. The two public files were also compiled separately in a fresh directory with no project proof modules on the import path.

The complete clean build and the hosted CI run are separate reproducibility checks. They have not been run for this distribution. No compiled project objects are distributed.

## Scope of the audit

The two main mathematical conclusions are `Borcea.borcea_first_variance` and `Borcea.equality_at_root`. The theorem `Borcea.borcea_first_variance_explicit` uses only the standard polynomial and real or complex expressions in its expanded proposition. The positive-variance geometric classification is `Borcea.first_variance_eq_iff_roots`. All four have individual axiom reports at the end of the full audit.

The three permitted assumptions are propositional extensionality, classical choice and soundness of quotient types. The audit traverses the actual dependencies of declarations in the imported environment. The Python source checks are an additional safeguard. The 13 tests in [test_dependency_checks.py](../scripts/test_dependency_checks.py) include incorrect imports, missing modules, cycles, proof placeholders and attempted use of native reduction.

Neither a numerical search program nor a Python count is an assumption of the theorems. The proofs establish the implications from the finite tests to the mathematical inequalities, and use Lean kernel reduction to check the integer data. See §§7 and 12 of the [paper](../manuscript/borcea-first-variance.pdf). The larger-exponent corollary and the historical discussion are outside the scope of the Lean audit.

## Reproduction

Run these commands from the repository root with Git, Elan and Python 3.10 or later.

```sh
python3 scripts/verify.py --manifest
python3 scripts/test_dependency_checks.py
python3 scripts/count_certificates.py | diff -u verification/counts.txt -
lake exe cache get
lake env python3 scripts/check_statement_isolation.py
lake env python3 scripts/verify.py --jobs 2
```

The last command checks the manifest and source graph, elaborates the project in dependency order in a temporary directory, and runs the three Lean checks. The source graph is intentionally flat within the `Borcea` directory. To reduce memory pressure, choose `--jobs 1`. To resume a long verification, add `--resume .replay` on the initial and subsequent runs. A cache is selected by the Lean version and file manifest. Each completed local object has a digest. Use a fresh temporary build to check an untrusted copy independently.

The SHA-256 manifest covers the distributed files, including these records, apart from the manifest itself. It detects differences from this snapshot. Verifying authorship would require a separate digital signature. Rebuilding the PDF may change its byte hash even when the typeset mathematics is unchanged.
