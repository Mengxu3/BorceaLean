import Borcea.SevenNodeRound
import Borcea.SevenProjection

/-! # Lower bounds on the projected samples of the product -/
namespace Borcea.Seven.Region
open Borcea.Central

theorem loNode_bound {m : ℕ} {r : Residual m} {d : Region} (hd : d.Fits r)
    {j M : ℕ} (hM : ‖endpointF9 r.a r.w ((j:ℝ)/100)‖ ≤ val M) (hM' : M ≤ S) :
    val (d.loNode j M)-1 ≤ d.proj r ((j:ℝ)/100) := by
  rw [loNode]
  split
  next hj =>
    obtain ⟨w,hw,hm,hi,hl,hu⟩ := projection hd hj.1 hj.2
    rw [hw]
    exact signedLower_le (cLo_le (hi.trans (theta_bound hd _))) (modulusLo_le hd hl)
      (le_modulusHi hd (hm.trans_le hM) hu) ((modulusHi_le _ _ _).trans hM')
  next =>
    have he := Complex.abs_re_le_norm (Complex.exp ((d.angle r:ℂ)*Complex.I) *
      endpointF9 r.a r.w ((j:ℝ)/100))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at he
    refine le_trans ?_ (abs_le.mp (he.trans hM)).1
    unfold val
    rw [Nat.cast_sub hM']
    unfold S
    push_cast
    exact le_of_eq (by ring)

end Borcea.Seven.Region
