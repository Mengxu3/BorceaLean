import Borcea.CentralPlane
import Borcea.CentralPlaneCheck

/-! # Soundness of the scaled Bernstein and circle tests -/

namespace Borcea.Central.Plane
open CriticalRow
noncomputable section

private theorem mark_sound {ap am bp bm cp cm e x y : ℕ}
    (h : mark ap am bp bm cp cm e x y) :
    0 ≤ 3*((ap:ℝ)-am)*x*x*y + ((bp:ℝ)-bm)*x*(x+2*(y:ℝ)) +
      ((cp:ℝ)-cm)*(2*x+(y:ℝ))-3*e := by
  unfold mark at h
  have hr := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_ble_eq_true h)
  unfold term at hr
  simp only [Nat.add_eq,Nat.mul_eq] at hr
  push_cast at hr
  linear_combination hr

set_option maxHeartbeats 800000 in
theorem curve_sound {ap am bp bm cp cm e l u : ℕ}
    (h : curve ap am bp bm cp cm e l u) :
    CubicCheck (((ap:ℝ)-am)/N) (((bp:ℝ)-bm)/(N*D)) (((cp:ℝ)-cm)/(N*(D:ℝ)^2))
      (-(e:ℝ)/(N*(D:ℝ)^3)) ((l:ℝ)/D) ((u:ℝ)/D) := by
  simp only [curve, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl,hu⟩,hlu⟩,hul⟩ := h
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have hd : 0 < (D:ℝ) := by norm_num [D]
  unfold CubicCheck cubic CriticalRow.slope
  refine ⟨?_,?_,?_,?_⟩
  · have h := mark_sound hl
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 3*(N:ℝ)*(D:ℝ)^3)
    field_simp
    linear_combination h
  · have h := mark_sound hu
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 3*(N:ℝ)*(D:ℝ)^3)
    field_simp
    linear_combination h
  · have h := mark_sound hlu
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (N:ℝ)*(D:ℝ)^3)
    field_simp
    linear_combination h
  · have h := mark_sound hul
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (N:ℝ)*(D:ℝ)^3)
    field_simp
    linear_combination h

def Coeff.W (c : Coeff) : ℝ := ((c.wp:ℝ)-c.wm)/N
def Coeff.Z (c : Coeff) : ℝ := (c.z:ℝ)/N
def Coeff.B (c : Coeff) : ℝ := ((c.bp:ℝ)-c.bm)/N

theorem circle_sound {c : Coeff} {a r : ℕ} {y : ℝ} (hy : (c.e:ℝ)/N = y^2)
    (h : circle c a r) : 0 ≤ CriticalRow.unit ((a:ℝ)/D) y c.W c.Z c.B ((r:ℝ)/D) := by
  unfold circle at h
  have hr := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_ble_eq_true h)
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq] at hr
  push_cast at hr
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have hd : 0 < (D:ℝ) := by norm_num [D]
  unfold CriticalRow.unit Coeff.W Coeff.Z Coeff.B
  rw [← hy]
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (N:ℝ)*(D:ℝ)^2)
  field_simp
  linear_combination hr

set_option maxHeartbeats 600000 in
theorem tests_sound {c : Coeff} {a l u : ℕ} {y : ℝ} (hy : (c.e:ℝ)/N = y^2)
    (hlu : l ≤ u) (h : tests c a l u) :
    Check ((a:ℝ)/D) y c.W c.Z c.B ((l:ℝ)/D) ((u:ℝ)/D) := by
  have hd : 0 < (D:ℝ) := by norm_num [D]
  have hn : 0 < (N:ℝ) := by norm_num [N]
  simp only [tests, Bool.and_eq_true,Nat.add_eq,Nat.mul_eq,Nat.pow_eq] at h
  obtain ⟨hpos,hneg⟩ := h
  constructor
  · have he := curve_sound hpos
    push_cast at he
    unfold Coeff.W Coeff.Z Coeff.B
    rw [← hy]
    convert he using 1 <;> field_simp <;> ring
  · split at hneg
    next hu =>
      left
      have he := curve_sound hneg
      rw [Nat.cast_sub (show u ≤ a by omega),Nat.cast_sub (show l ≤ a by omega)] at he
      push_cast at he
      unfold Coeff.W Coeff.Z Coeff.B
      rw [← hy]
      constructor
      · rw [div_le_iff₀ hd]
        have hr : (u:ℝ)+D ≤ a := by exact_mod_cast hu
        field_simp
        linarith
      · convert he using 1 <;> field_simp <;> ring
    next hu =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at hneg
      obtain ⟨⟨hal,hl⟩,hu⟩ := hneg
      right
      refine ⟨?_,circle_sound hy hl,circle_sound hy hu⟩
      have hr : (a:ℝ) ≤ l+D := by exact_mod_cast hal
      field_simp
      linarith


end
end Borcea.Central.Plane
