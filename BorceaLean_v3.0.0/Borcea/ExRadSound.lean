import Borcea.ExRadCast

namespace Borcea.Exterior.Boundary
noncomputable section
variable {s : Bool} {a b z l r c d e f : ℤ} {y p j : ℝ}

structure InRange (a b z : ℤ) (y p j : ℝ) : Prop where
  hy : 1 ≤ y
  hy' : y ≤ 12
  hp : 0 ≤ p
  hp' : p ≤ 1
  hj : -1 ≤ j
  hj' : j ≤ 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  hz : 0 ≤ z
  low : a*y ≤ 30*p
  high : 30*p ≤ b*y
  stop : p*(10*y+z) ≤ 10*y

theorem possible (h : InRange a b z y p j) (hl : val l ≤ y) (hr : y ≤ val r)
    (hc : val c ≤ p) (hd : p ≤ val d) :
    ¬ (30*c > b*r ∨ 30*d < a*l ∨ c*(10*r+z*N) > 10*N*r) := by
  have ha : 0 ≤ (a:ℝ) := by exact_mod_cast h.ha
  have hb : 0 ≤ (b:ℝ) := by exact_mod_cast h.hb
  have hz : 0 ≤ (z:ℝ) := by exact_mod_cast h.hz
  have h₁ : 30*(c:ℝ) ≤ b*r := by
    have := mul_le_mul_of_nonneg_left hr hb
    unfold val at hc this
    linarith only [hc,this,h.high]
  have h₂ : (a:ℝ)*l ≤ 30*d := by
    have := mul_le_mul_of_nonneg_left hl ha
    unfold val at hd this
    linarith only [hd,this,h.low]
  have h₃ : (c:ℝ)*(10*r+z*(N:ℝ)) ≤ 10*N*r := by
    have hr' : 1 ≤ val r := h.hy.trans hr
    have hi := mul_le_mul_of_nonneg_right hc (show 0 ≤ 10*val r+z by linarith)
    have hj := mul_nonneg (sub_nonneg.mpr h.hp') (sub_nonneg.mpr hr)
    unfold val at hi hj
    norm_num [N]
    linarith only [h.stop,hi,hj]
  have u : 30*c ≤ b*r := by exact_mod_cast h₁
  have v : a*l ≤ 30*d := by exact_mod_cast h₂
  have w : c*(10*r+z*N) ≤ 10*N*r := by exact_mod_cast h₃
  exact fun he => he.elim (not_lt.mpr u) fun e' => e'.elim (not_lt.mpr v) (not_lt.mpr w)

theorem cell_sound (h : InRange a b z y p j) (hl : val l ≤ y) (hr : y ≤ val r)
    (hc : val c ≤ p) (hd : p ≤ val d) (he : val e ≤ j) (hf : j ≤ val f)
    (h₀ : N ≤ l) (h₁ : 0 ≤ c) (h₂ : d ≤ N) (h₃ : -N ≤ e) (h₄ : f ≤ N)
    (ok : cell s a b z l r c d e f = true) :
    poly y p j ≤ Real.exp (2*lin s y p j) := by
  simp only [cell,Bool.or_eq_true,decide_eq_true_eq] at ok
  have hv := int_exp s l r c d e f h₀ (ok.resolve_left (possible h hl hr hc hd))
  have hv₀ := val_le.mpr h₀
  have hv₁ := val_le.mpr h₁
  have hv₂ := val_le.mpr h₂
  have hv₃ := val_le.mpr h₃
  have hv₄ := val_le.mpr h₄
  rw [val_N] at hv₀ hv₂ hv₄
  rw [val_zero] at hv₁
  rw [val_neg] at hv₃
  refine (poly_mono h.hy hr hv₁ hc h.hp' h.hj hf hv₄).trans (hv.trans (exp_bound ?_ ?_))
  · exact le_min (lin_floor s hv₀ hv₁ (hc.trans h.hp') hv₃)
      (lin_floor s hv₀ (h.hp.trans hd) hv₂ hv₃)
  · exact (lin_min s hc hd (he.trans h.hj')).trans
      ((lin_inc s hv₀ hl h.hp h.hp' (he.trans h.hj')).trans (lin_right s h.hy h.hp he))

theorem check_sound (h : InRange a b z y p j) {n : ℕ}
    (ok : check s a b z n l r c d e f = true)
    (hl : val l ≤ y) (hr : y ≤ val r) (hc : val c ≤ p) (hd : p ≤ val d)
    (he : val e ≤ j) (hf : j ≤ val f) (h₀ : N ≤ l)
    (h₁ : 0 ≤ c) (h₂ : d ≤ N) (h₃ : -N ≤ e) (h₄ : f ≤ N) :
    poly y p j ≤ Real.exp (2*lin s y p j) := by
  induction n generalizing l r c d e f with
  | zero =>
    rw [check] at ok
    exact cell_sound h hl hr hc hd he hf h₀ h₁ h₂ h₃ h₄ ok
  | succ n ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · exact cell_sound h hl hr hc hd he hf h₀ h₁ h₂ h₃ h₄ ok
    have ht := val_le.mp (hl.trans hr)
    have hu := val_le.mp (hc.trans hd)
    have hv := val_le.mp (he.trans hf)
    split at ok
    · simp only [Bool.and_eq_true] at ok
      rcases le_total y (val ((l+r)/2)) with q|q
      · exact ih ok.1 hl q hc hd he hf h₀ h₁ h₂ h₃ h₄
      · exact ih ok.2 q hr hc hd he hf (by omega) h₁ h₂ h₃ h₄
    · split at ok
      · simp only [Bool.and_eq_true] at ok
        rcases le_total j (val ((e+f)/2)) with q|q
        · exact ih ok.1 hl hr hc hd he q h₀ h₁ h₂ h₃ (by omega)
        · exact ih ok.2 hl hr hc hd q hf h₀ h₁ h₂ (by omega) h₄
      · simp only [Bool.and_eq_true] at ok
        rcases le_total p (val ((c+d)/2)) with q|q
        · exact ih ok.1 hl hr hc q he hf h₀ h₁ (by omega) h₃ h₄
        · exact ih ok.2 hl hr q hd he hf h₀ (by omega) h₂ h₃ h₄

theorem initial_sound (h : InRange a b z y p j)
    (ok : check s a b z 28 N (12*N) 0 N (-N) N = true) :
    poly y p j ≤ Real.exp (2*lin s y p j) :=
  check_sound h ok (val_N.trans_le h.hy) (h.hy'.trans_eq (by norm_num [val,N]))
    (val_zero.trans_le h.hp) (h.hp'.trans_eq val_N.symm) (val_neg.trans_le h.hj)
    (h.hj'.trans_eq val_N.symm) le_rfl le_rfl le_rfl le_rfl le_rfl

end
end Borcea.Exterior.Boundary
