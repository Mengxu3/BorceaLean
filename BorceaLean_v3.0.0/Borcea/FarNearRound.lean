import Borcea.FarNearCast
import Borcea.FarOriginTree

/-!
# Rational radii, mean and connector for a box

The disk radii have denominator 128. The mean used for the
interpolation bound has denominator 10^7. The connector uses
the original rational mean, as in the verifier.
-/

namespace Borcea.Far.FiniteSplit
namespace Box

def up128 (x : ℚ) : ℚ := (⌈x*128⌉₊ : ℚ)/128

def up7 (x : ℚ) : ℚ := (⌈x*10000000⌉₊ : ℚ)/10000000

theorem le_up128 (x : ℚ) : x ≤ up128 x := by
  rw [up128,le_div_iff₀ (by norm_num : (0:ℚ) < 128)]
  exact Nat.le_ceil _

theorem le_up7 (x : ℚ) : x ≤ up7 x := by
  rw [up7,le_div_iff₀ (by norm_num : (0:ℚ) < 10000000)]
  exact Nat.le_ceil _

def threshold (m k : ℕ) : ℚ := (sepEntry m (k+1):ℚ)/100

def W (b : Box) (m k : ℕ) : ℚ := boxW m k (threshold m k) b.A b.t b.v b.x

def Wup (b : Box) (m k : ℕ) : ℚ := up7 (b.W m k)

def R (b : Box) (m k : ℕ) (δ : ℚ) : ℚ :=
  if k = 0 then 0 else up128 (boxR m k b.A b.B b.v b.x δ)

def S (b : Box) (m k : ℕ) (δ : ℚ) : ℚ :=
  if k = 0 then 0 else up128 (boxS m k (threshold m k) b.A b.B b.t b.v b.x δ)

def C (b : Box) (m k h : ℕ) (δ : ℚ) : ℚ :=
  boxC m k h (b.W m k) (b.y/b.t/h) δ

end Box
variable {m k h : ℕ} (d : FiniteSplit m k h) {b : Box} {δ : ℚ}

theorem W_rat (hlo : d.lo = sep m (k+1)) (hb : d.InBox b) :
    d.W ≤ (b.W m k:ℝ) := by
  have ht : (Box.threshold m k:ℝ) = d.lo := by
    rw [hlo,Box.threshold,sep]; push_cast; rfl
  rw [Box.W,cast_boxW,ht]
  exact d.W_box hb.A hb.t hb.v hb.x

theorem W_round (hlo : d.lo = sep m (k+1)) (hb : d.InBox b) :
    d.W ≤ (b.Wup m k:ℝ) :=
  (d.W_rat hlo hb).trans (by exact_mod_cast Box.le_up7 (b.W m k))

theorem R_round (hb : d.InBox b) (hδ : 0 < δ) :
    d.R δ ≤ (b.R m k δ:ℝ) := by
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  by_cases hk : k = 0
  · have he : min (d.a/d.D) (((m:ℝ)+1-d.U+(k-1:ℝ)*d.T)/k) ≤ 0 :=
      (min_le_right _ _).trans_eq (by rw [show (k:ℝ) = 0 by exact_mod_cast hk,div_zero])
    rw [Box.R,if_pos hk,Rat.cast_zero]
    exact div_nonpos_of_nonpos_of_nonneg he hδ'.le
  rw [Box.R,if_neg hk]
  refine le_trans ?_ (Rat.cast_le.mpr (Box.le_up128 _))
  rw [cast_boxR]
  exact d.R_box (Nat.pos_of_ne_zero hk) hb.A hb.B hb.v hb.x hδ'

theorem S_round (hlo : d.lo = sep m (k+1)) (hb : d.InBox b) (hδ : 0 < δ) :
    d.S δ ≤ (b.S m k δ:ℝ) := by
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  by_cases hk : k = 0
  · refine (min_le_left _ _).trans ((d.R_round hb hδ).trans_eq ?_)
    simp [Box.R,Box.S,hk]
  have ht : (Box.threshold m k:ℝ) = d.lo := by
    rw [hlo,Box.threshold,sep]; push_cast; rfl
  rw [Box.S,if_neg hk]
  refine le_trans ?_ (Rat.cast_le.mpr (Box.le_up128 _))
  rw [cast_boxS,ht]
  exact d.S_box (Nat.pos_of_ne_zero hk) hb.A hb.B hb.t hb.v hb.x hδ'

theorem ρ_rat (hb : d.InBox b) :
    d.ρ ≤ ((b.y/b.t/h:ℚ):ℝ) := by
  have hp : (0:ℝ) < b.t := zero_lt_one.trans hb.tpos
  have hw := (div_le_div_of_nonneg_right hb.y d.T_pos.le).trans
    (div_le_div_of_nonneg_left (d.U_nonneg.trans hb.y) hp hb.t)
  push_cast
  exact div_le_div_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) h)

theorem C_rat (hlo : d.lo = sep m (k+1)) (hb : d.InBox b) (hδ : 0 < δ) :
    d.Cbound δ ≤ (b.C m k h δ:ℝ) := by
  rw [Box.C,cast_boxC]
  exact d.C_box (by exact_mod_cast hδ) (d.W_rat hlo hb) (d.ρ_rat hb)

end Borcea.Far.FiniteSplit
