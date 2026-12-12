import Borcea.ExteriorFirstCost
import Mathlib.Tactic

/-! # Exact integer evaluation of the initial rectangles -/
namespace Borcea.Exterior.NatRange

private theorem ceil_fraction (n p : ℕ) (hp : 0 < p) :
    ⌈(n:ℚ)/p⌉₊ = (n+p-1)/p := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le,div_le_iff₀ (by positivity),Nat.div_le_iff_le_mul_add_pred hp]
  norm_cast
  rw [mul_comm k p]
  omega

private theorem cast_distance {x y z : ℕ} (h : x ≤ z) :
    (↑(max (z-y) (y-x)):ℚ) = max ((z:ℚ)-y) ((y:ℚ)-x) := by
  have hx : (x:ℚ) ≤ z := by exact_mod_cast h
  rcases le_total x y with ha|ha
  · rcases le_total y z with hb|hb
    · rw [Nat.cast_max,Nat.cast_sub ha,Nat.cast_sub hb]
    · have hh : (z:ℚ) ≤ y := by exact_mod_cast hb
      rw [Nat.sub_eq_zero_of_le hb,max_eq_right (Nat.zero_le _),
        Nat.cast_sub ha,max_eq_right (by linarith)]
  · have hh : (y:ℚ) ≤ x := by exact_mod_cast ha
    rw [Nat.sub_eq_zero_of_le ha,max_eq_left (Nat.zero_le _),
      Nat.cast_sub (ha.trans h),max_eq_left (by linarith)]

private theorem distance (g : NatGrid) (i : ℕ) (hn : 0 < g.n) :
    max (((i+1:ℕ):ℚ)/g.n - g.g.h) (g.g.h-(i:ℚ)/g.n) =
    (distNum g i:ℚ)/(g.n*1000000000:ℚ) := by
  unfold distNum NatGrid.g
  rw [cast_distance (by omega : i*1000000000 ≤ (i+1)*1000000000),
    ← max_div_div_right (by positivity : 0 ≤ (g.n:ℚ)*1000000000)]
  push_cast
  congr 1 <;> field_simp

private theorem bounds (d : NatRange) (g : NatGrid) {i : ℕ} (hi : i < g.k)
    (hvalid : d.r.valid g.g = true) : 0 < g.n ∧ i+1 < g.n ∧ g.h < 1000000000 := by
  simp only [Range.valid,Grid.c,NatGrid.g,decide_eq_true_eq] at hvalid
  obtain ⟨_,_,_,_,_,hh,hn,_,hc⟩ := hvalid
  rw [div_le_iff₀ (by positivity)] at hc
  have he : (g.k:ℚ) < g.n := by linarith [(show 0 < (g.n:ℚ) by positivity)]
  have hf : g.k < g.n := by exact_mod_cast he
  have hp : (g.h:ℚ) < 1000000000 := by linarith
  exact ⟨hn,by omega,by exact_mod_cast hp⟩

private theorem right_fraction (d : NatRange) (g : NatGrid) (i : ℕ) (hn : 0 < g.n)
    (hk : i+1 < g.n) (hh : g.h < 1000000000) :
    let Y := ((i+1:ℕ):ℚ)/g.n
    ((Y+g.g.h)*d.r.B+d.r.T^2/2)/((1-Y^2)*(1-g.g.h^2)) =
      (g.n:ℚ)*(d.rightNum g i:ℚ)/(rightDen g i:ℚ) := by
  have hn' : 0 < (g.n:ℚ) := by positivity
  have hi' : ((i+1:ℕ):ℚ) < g.n := by exact_mod_cast hk
  have hh' : (g.h:ℚ) < 1000000000 := by exact_mod_cast hh
  have he : 0 < (g.n:ℚ)^2-((i+1:ℕ):ℚ)^2 := by nlinarith
  have hf : 0 < (1000000000:ℚ)^2-(g.h:ℚ)^2 := by nlinarith
  intro Y
  have h1 : 1-Y^2 = ((g.n:ℚ)^2-((i+1:ℕ):ℚ)^2)/(g.n:ℚ)^2 := by unfold Y; field_simp
  have h2 : 1-g.g.h^2 = ((1000000000:ℚ)^2-(g.h:ℚ)^2)/1000000000^2 := by
    simp only [NatGrid.g]
    ring
  rw [h1,h2]
  unfold Y NatGrid.g r rightNum rightDen
  rw [Nat.cast_mul (2*_),Nat.cast_mul 2,Nat.cast_sub (Nat.pow_le_pow_left hk.le 2),
    Nat.cast_sub (Nat.pow_le_pow_left hh.le 2)]
  push_cast at he ⊢
  have hf' : (1000000000000000000:ℚ) - (g.h:ℚ)^2 ≠ 0 := by norm_num at hf; exact (sub_pos.mpr hf).ne'
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem firstCost_eq (d : NatRange) (g : NatGrid) {i E : ℕ} (hi : i < g.k)
    (hvalid : d.r.valid g.g = true)
    (hE : d.r.E ((i:ℚ)/g.n) (((i+1:ℕ):ℚ)/g.n) = (E:ℚ)/1000000000) :
    ⌈d.r.first g.g i * 1000000000⌉₊ = d.firstCost g i E := by
  obtain ⟨hn,hk,hh⟩ := bounds d g hi hvalid
  have hl : 0 < leftDen g i := by unfold leftDen; positivity
  have hr : 0 < rightDen g i := by
    have hj := Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)
    have hv := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
    unfold rightDen
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hj)) (Nat.sub_pos_of_lt hv)
  have hd : 0 < firstDen g i := by unfold firstDen; positivity
  have ha : 1/((1+(i:ℚ)/g.n)*(1+g.g.h)) =
      (g.n:ℚ)*1000000000/(leftDen g i:ℚ) := by
    unfold leftDen NatGrid.g
    push_cast
    field_simp
  have hb := right_fraction d g i hn hk hh
  unfold firstCost
  rw [← ceil_fraction _ _ hd]
  congr 1
  change max (((i+1:ℕ):ℚ)/g.n-g.g.h) (g.g.h-(i:ℚ)/g.n) *
    Jbox ((i:ℚ)/g.n) (((i+1:ℕ):ℚ)/g.n) g.g.h d.r.T d.r.B *
    d.r.E ((i:ℚ)/g.n) (((i+1:ℕ):ℚ)/g.n) * 1000000000 = _
  rw [distance g i hn,Jbox,ha,hb,hE]
  unfold firstNum firstDen
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
end Borcea.Exterior.NatRange
