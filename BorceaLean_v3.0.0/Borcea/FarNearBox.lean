import Borcea.FarNearRadius
import Borcea.FarBridgeBound

/-!
# Bounds on the retained factors and the connector over a whole box

All evaluation formulas work over either rational or real numbers.
The second radius includes the minimum with the first one, so both
can be rounded upward independently.
-/
namespace Borcea.Far
noncomputable section

section Formulas
variable {α : Type} [Field α] [LinearOrder α]

def boxD (m k : ℕ) (A v x : α) : α :=
  max 1 ((k:α)*A-m+x-(k-1:α)*v)

def boxE (m k : ℕ) (lo A t v x : α) : α :=
  max (max (boxD m k A v x) (A-((m:α)-x)/k)) (if lo < t then t else 1)

def boxH (m k : ℕ) (lo A t x : α) : α :=
  max (max 0 ((k:α)*(A-1)-m+x)) (if lo < t then t-1 else 0)

def boxW (m k : ℕ) (lo A t v x : α) : α :=
  ((m:α)-x-(A/v-1)*boxH m k lo A t x)/k

def boxR (m k : ℕ) (A B v x δ : α) : α :=
  min (B/boxD m k A v x) (((m:α)+1-x+(k-1:α)*v)/k)/δ

def boxS (m k : ℕ) (lo A B t v x δ : α) : α :=
  min (boxR m k A B v x δ) (B/boxE m k lo A t v x/δ)

def boxC (m k h : ℕ) (W r δ : α) : α :=
  ((m:α)+1)*r^(h+1)/(((h:α)+1)*δ)*(max W ((W+r)/δ))^k

end Formulas

namespace FiniteSplit
variable {m k h : ℕ} (d : FiniteSplit m k h) {A B t v x δ : ℝ}

theorem D_box (hk : 0 < k) (ha : A ≤ d.a) (hv : d.T ≤ v) (hx : x ≤ d.U) :
    boxD m k A v x ≤ d.D := by
  have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine max_le_max le_rfl ?_
  exact sub_le_sub (add_le_add (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) _) hx)
    (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₀))

theorem E_box (hk : 0 < k) (ha : A ≤ d.a) (ht : t ≤ d.T) (hv : d.T ≤ v) (hx : x ≤ d.U) :
    boxE m k d.lo A t v x ≤ d.E := by
  unfold boxE
  refine max_le (le_trans (max_le_max (d.D_box hk ha hv hx) ?_) (le_max_left _ _)) ?_
  · exact sub_le_sub ha (div_le_div_of_nonneg_right (sub_le_sub_left hx _) (by positivity))
  · split
    · rename_i h
      have he : d.J = 1 := if_pos (h.trans_le ht)
      unfold E
      rw [he,one_mul]
      exact ht.trans (le_max_right _ _)
    · exact d.D_one.trans d.E_ge

theorem H_box (ha : A ≤ d.a) (ht : t ≤ d.T) (hx : x ≤ d.U) :
    boxH m k d.lo A t x ≤ d.H := by
  unfold boxH
  have hb : (k:ℝ)*(A-1)-m+x ≤ (k:ℝ)*(d.a-1)-m+d.U := by gcongr
  refine max_le (le_trans (max_le_max le_rfl hb) (le_max_left _ _)) ?_
  split
  · rename_i h
    have he : d.J = 1 := if_pos (h.trans_le ht)
    unfold H
    rw [he,one_mul]
    exact (sub_le_sub_right ht 1).trans (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem W_box (ha : A ≤ d.a) (ht : t ≤ d.T) (hv : d.T ≤ v) (hx : x ≤ d.U) :
    d.W ≤ boxW m k d.lo A t v x := by
  have h₀ : 0 ≤ boxH m k d.lo A t x := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₁ : A/v-1 ≤ d.a/d.T-1 := sub_le_sub_right
    ((div_le_div_of_nonneg_right ha (d.T_pos.le.trans hv)).trans
      (div_le_div_of_nonneg_left d.a_nonneg d.T_pos hv)) _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  exact sub_le_sub (sub_le_sub_left hx _) (mul_le_mul h₁ (d.H_box ha ht hx) h₀ d.coeff_nonneg)

theorem R_box (hk : 0 < k) (ha : A ≤ d.a) (hb : d.a ≤ B)
    (hv : d.T ≤ v) (hx : x ≤ d.U) (hδ : 0 < δ) :
    d.R δ ≤ boxR m k A B v x δ := by
  have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < boxD m k A v x := zero_lt_one.trans_le (le_max_left _ _)
  apply div_le_div_of_nonneg_right _ hδ.le
  refine min_le_min (div_le_div₀ (d.a_nonneg.trans hb) hb hp (d.D_box hk ha hv hx)) ?_
  exact div_le_div_of_nonneg_right
    (add_le_add (sub_le_sub_left hx _) (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₀)))
    (by positivity)

theorem S_box (hk : 0 < k) (ha : A ≤ d.a) (hb : d.a ≤ B)
    (ht : t ≤ d.T) (hv : d.T ≤ v) (hx : x ≤ d.U) (hδ : 0 < δ) :
    d.S δ ≤ boxS m k d.lo A B t v x δ := by
  have hp : 0 < boxD m k A v x := zero_lt_one.trans_le (le_max_left _ _)
  have hp' : 0 < boxE m k d.lo A t v x :=
    hp.trans_le (le_trans (le_max_left _ _) (le_max_left _ _))
  unfold S
  rw [← div_div]
  exact min_le_min (d.R_box hk ha hb hv hx hδ) (div_le_div_of_nonneg_right
    (div_le_div₀ (d.a_nonneg.trans hb) hb hp' (d.E_box hk ha ht hv hx)) hδ.le)

theorem C_box {W r : ℝ} (hδ : 0 < δ) (hW : d.W ≤ W) (hr : d.ρ ≤ r) :
    d.Cbound δ ≤ boxC m k h W r δ := by
  have h₀ := d.ρ_nonneg
  have h₁ := d.W_nonneg
  have h₂ := h₀.trans hr
  have h₃ := h₁.trans hW
  unfold Cbound boxC
  gcongr

end FiniteSplit
end
end Borcea.Far
