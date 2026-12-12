import Borcea.ExteriorMesh
import Borcea.ExteriorRange
import Borcea.ExteriorBoxes
import Borcea.ExteriorGBound

/-! Bounds on the initial and terminal mesh sums for one box. -/
open Real Set MeasureTheory
namespace Borcea.Exterior.Range
noncomputable section
variable {m : ℕ} {r : Residual m} {d : Range} {g : Grid}

structure Valid (d : Range) (g : Grid) : Prop where
  t : 0 ≤ d.t
  T : d.T ≤ 1/2
  b : 0 ≤ d.b
  L : 0 < d.L
  h : 0 ≤ g.h
  H : g.h ≤ 1/4
  n : 0 < g.n
  k : g.k ≤ 2*g.n
  c : g.c ≤ 9/10

theorem Valid.of_bool (hv : d.valid g = true) : d.Valid g := by
  rw [valid,decide_eq_true_eq] at hv
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := hv
  exact ⟨a,b,c,d,e,f,g,h,i⟩

theorem Valid.cutoff (hv : d.Valid g) : (g.c:ℝ) ≤ 9/10 := by
  simpa using (Rat.cast_le (K:=ℝ)).mpr hv.c

theorem Covers.product (hr : d.Covers r) (ha : 2 ≤ r.a) (hv : d.Valid g)
    {x : ℝ} {y Y : ℚ} (hy : 0 ≤ y) (hlo : (y:ℝ) ≤ x) (hhi : x ≤ (Y:ℝ))
    (hx : x ≤ r.a-shift r.a) : ‖endpointF9 r.a r.w x‖ ≤ (d.E y Y:ℝ) := by
  have hy' : (0:ℝ) ≤ y := by exact_mod_cast hy
  have h1 := G_bound r ha (hy'.trans hlo) hx hy hlo hhi hv.t hr.t hr.T hv.T hv.b hr.b hr.B
  have hg := G_nonneg y Y d.t d.T d.b d.B
  have he := decayUpper_bound (mul_nonneg hv.L.le hg)
  rw [Rat.cast_mul] at he
  refine h1.trans ((exp_le_exp.mpr ?_).trans he)
  have hh : (0:ℝ) ≤ G y Y d.t d.T d.b d.B := by exact_mod_cast hg
  linarith only [mul_le_mul_of_nonneg_right hr.L hh]

theorem Covers.prefix (hr : d.Covers r) (ha : 2 ≤ r.a) (hv : d.Valid g) :
    (∫ x in (0:ℝ)..(g.c:ℝ), |x-(g.h:ℝ)| * partsK r.a r.w (1/r.a) g.h x *
      ‖endpointF9 r.a r.w x‖) ≤ (d.U:ℝ)*(meshCost g.n g.k (d.first g):ℝ) := by
  have h0 : (0:ℝ)/g.n ≤ (g.c:ℝ) := by unfold Grid.c; rw [zero_div]; positivity
  have hv0 : ((0:ℕ):ℝ)/g.n ≤ (g.c:ℝ) := by simpa using h0
  let f (x : ℝ) := |x-(g.h:ℝ)| * partsK r.a r.w (1/r.a) g.h x * ‖endpointF9 r.a r.w x‖
  have hs : ∀ i < g.k, ∀ x : ℝ, ((0+i:ℕ):ℝ)/g.n ≤ x →
      x ≤ ((0+(i+1):ℕ):ℝ)/g.n → x ≤ (g.c:ℝ) → f x ≤ (d.U:ℝ)*(d.first g i:ℝ) := by
    intro i hi x hl hu hx
    let y := (i:ℚ)/g.n
    let Y := ((i+1:ℕ):ℚ)/g.n
    have hy : 0 ≤ y := by unfold y; positivity
    have hy' : (y:ℝ) ≤ x := by simpa [y] using hl
    have hY' : x ≤ (Y:ℝ) := by simpa [Y] using hu
    have hY : Y ≤ 9/10 := by
      apply le_trans _ hv.c
      unfold Y Grid.c
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi : ((i+1:ℕ):ℚ) ≤ g.k) (by positivity)
    have hJ := Jbox_bound r ha hy hy' hY' hY hv.h hv.H hr.T hr.B
    have he := hr.product ha hv hy hy' hY' (by linarith [hv.cutoff,shift_le ha])
    have hp : 0 < (m:ℝ)/r.a := div_pos (by exact_mod_cast r.positive_degree) r.pos
    have hk : 0 ≤ partsK r.a r.w (1/r.a) g.h x := by unfold partsK; positivity
    have hj : (0:ℝ) ≤ Jbox y Y g.h d.T d.B :=
      nonneg_of_mul_nonneg_right (hk.trans hJ) hp
    have hdist : |x-(g.h:ℝ)| ≤ ((max (Y-g.h) (g.h-y):ℚ):ℝ) := by
      push_cast
      rw [abs_le]
      constructor
      · linarith [le_max_right ((Y:ℝ)-g.h) ((g.h:ℝ)-y)]
      · exact (sub_le_sub_right hY' _).trans (le_max_left _ _)
    have hJ' := hJ.trans (mul_le_mul_of_nonneg_right hr.U hj)
    refine (mul_le_mul (mul_le_mul hdist hJ' hk ((abs_nonneg _).trans hdist)) he
      (norm_nonneg _) (mul_nonneg ((abs_nonneg _).trans hdist) (hk.trans hJ'))).trans_eq ?_
    change _ = (d.U:ℝ)*((max (Y-g.h) (g.h-y) * Jbox y Y g.h d.T d.B * d.E y Y:ℚ):ℝ)
    push_cast
    ring
  have h := mesh_bound hv.n hr.upos.le hv0 hs
  simpa [Grid.c,f] using h

theorem Covers.suffix (hr : d.Covers r) (ha : 2 ≤ r.a) (hv : d.Valid g) :
    ((m:ℝ)/r.a)*(∫ x in (g.c:ℝ)..min 2 (r.a-shift r.a), ‖endpointF9 r.a r.w x‖)
      ≤ (d.U:ℝ)*(meshCost g.n (2*g.n-g.k) (d.last g):ℝ) := by
  have h0 : (g.k:ℝ)/g.n ≤ r.a-shift r.a := by
    have hc := hv.cutoff
    rw [Grid.c,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hc
    linarith [shift_le ha]
  let f (x : ℝ) := ((m:ℝ)/r.a)*‖endpointF9 r.a r.w x‖
  have hs : ∀ i < 2*g.n-g.k, ∀ x : ℝ, ((g.k+i:ℕ):ℝ)/g.n ≤ x →
      x ≤ ((g.k+(i+1):ℕ):ℝ)/g.n → x ≤ r.a-shift r.a → f x ≤ (d.U:ℝ)*(d.last g i:ℝ) := by
    intro i _ x hl hu hx
    have he := hr.product ha hv (y:=((g.k+i:ℕ):ℚ)/g.n) (Y:=((g.k+(i+1):ℕ):ℚ)/g.n)
      (by positivity) (by push_cast; simpa using hl) (by push_cast; simpa using hu) hx
    exact mul_le_mul hr.U he (norm_nonneg _) hr.upos.le
  have h := mesh_bound hv.n hr.upos.le h0 hs
  have hn : (g.n:ℝ) ≠ 0 := by exact_mod_cast hv.n.ne'
  rw [Nat.add_sub_of_le hv.k,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hn] at h
  unfold f at h
  rw [intervalIntegral.integral_const_mul] at h
  simpa [Grid.c] using h

end
end Borcea.Exterior.Range
