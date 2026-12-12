import Borcea.CentralCheck
import Borcea.CentralVerified

/-! # The finite part of the central estimate

Here m is the degree of the derivative. The box covers 31 ≤ m ≤ 11999,
9/25 ≤ a ≤ 2, and 0 ≤ Re μ ≤ 9/10. Its subdivision has 5891 leaves.
330 use the derivative estimate and 5561 use the two integrals in
`CentralComparison`. The latter cover the imaginary coordinate with 18084
bands. The lists contain 686060 initial trapezoids and 116527 terminal
rectangles, with 31831 distinct critical support rows.

The integer coordinates in `CentralVerify000` through `CentralVerify118`
encode ordinary terms of type `Tree Witness`. Real coordinates have
denominator 10^10. `CentralRead` reads a tree in preorder. A tag 0, 1,
or 2 is followed by a cut in a, Re μ, or m, respectively, and the two
subtrees. A tag 3 is followed by an affine row. A tag 4 introduces a list
of bands. Each list begins with its length.

In each band the first three coordinates give the upper bound on |Im μ|,
the shift h, and the cut c between the integrals. Next come an endpoint,
a rule for the value at c, and the two lists of integration steps. Each
step has its right endpoint and a rule. The rule codes 0 and 1 use the
radial and trivial lower estimates. Codes 2i+2 and 2i+3 use the ratio
and shifted estimates with support row i. An endpoint code 0 selects the
origin. Code i+1 uses affine row i.

The reader only constructs the proposed witness. Each subtree has a
kernel proof by reduction of the boolean test. `Box.from_fast` transfers
that test to the formulas in `CentralCheckCode`. The larger cuts in
`CentralVerified` are assembled with `Box.Solved.a`, `Box.Solved.r`, and
`Box.Solved.m`. The proof below applies the analytic soundness theorem.
No external search program is needed for replay.
-/
namespace Borcea.Central

theorem central_finite {m : ℕ} (r : Residual m) (hm : 31 ≤ m) (hu : m ≤ 11999)
    (ha : 9/25 ≤ r.a) (hb : r.a ≤ 2) (hr : ‖primitiveMean r.a r.w‖ ≤ 9/10) :
    r.IntegralEstimate :=
  Box.central Box.test Box.test_sound (by decide : 11999 ≤ 99999)
    Verify.result r hm hu ha hb hr

end Borcea.Central
