import Borcea.LargeMean
import Borcea.SevenRunCode
import Borcea.SevenRegion
import Borcea.FarComplete

/-! The omission tests use the mean disk and its bound in norm.
The real coordinates are subdivided into closed intervals. -/
namespace Borcea.Seven
open Central
variable {m : ℕ} {r : Residual m} {d : Region}

theorem no_skip (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : skip d = true) : False := by
  have hh : val d.l^2+val d.i^2 ≤
      (primitiveMean r.a r.w).re^2+(primitiveMean r.a r.w).im^2 := by
    have hi := pow_le_pow_left₀ (show 0 ≤ val d.i by unfold val; positivity) hd.i 2
    rw [sq_abs] at hi
    exact add_le_add (pow_le_pow_left₀ (by unfold val;positivity) hd.l _) hi
  have hj := (mul_le_mul hd.a hh (by positivity) r.pos.le).trans r.mean_disk
  have hu := mul_le_mul_of_nonneg_left hd.re (by norm_num : (0:ℝ) ≤ 2)
  have hk := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hk
  simp only [skip,Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with h | h
  · have he : (81000000000000000000:ℝ) < (d.l:ℝ)^2+d.i^2 := by exact_mod_cast h
    unfold val at hh
    linarith only [hh,hk,he]
  · have he : 2*(d.r:ℝ)*10000000000^2 < (d.a:ℝ)*((d.l:ℝ)^2+d.i^2) := by
      unfold S at h
      exact_mod_cast h
    unfold val at hj hu
    linarith only [he,hj,hu]

theorem run_sound
    (leaf : ∀ {d : Region}, d.Fits r → ∀ {e : Ep} {u : Node} {ts : List Sample},
      d.check e u ts = true → False)
    (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {t : Run} (h : runcheck d t = true) : False := by
  induction t generalizing d with
  | «omit» => exact no_skip hd hn h
  | leaf b e u ts =>
    rw [runcheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact leaf (d := {d with β := b}) {hd with β := h.1} h.2
  | cutA u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total r.a (val ((d.a+d.b)/2)) with h₁|h₁
    · exact ih (d := {d with b := (d.a+d.b)/2}) {hd with b := h₁} h.1
    · exact jh (d := {d with a := (d.a+d.b)/2}) {hd with a := h₁} h.2
  | cutL u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total (primitiveMean r.a r.w).re (val ((d.l+d.r)/2)) with h₁|h₁
    · exact ih (d := {d with r := (d.l+d.r)/2}) {hd with re := h₁} h.1
    · exact jh (d := {d with l := (d.l+d.r)/2}) {hd with l := h₁} h.2
  | cutI u v ih jh =>
    simp only [runcheck,Bool.and_eq_true] at h
    rcases le_total |(primitiveMean r.a r.w).im| (val ((d.i+d.j)/2)) with h₁|h₁
    · exact ih (d := {d with j := (d.i+d.j)/2}) {hd with j := h₁} h.1
    · exact jh (d := {d with i := (d.i+d.j)/2}) {hd with i := h₁} h.2

theorem start_cover (r : Residual 6) : ∃ i : ℕ, i ≤ 16 ∧ (start i).Fits r := by
  have hm := r.primitiveMean_lt (by decide)
  have ha : 7/50 < r.a := r.projected (by decide) (by decide)
  have hb : r.a < 17/5 := r.radius_lt (by decide)
  let i := ⌊5*r.a⌋₊
  have hi : (i:ℝ) ≤ 5*r.a := Nat.floor_le (by have := r.pos;positivity)
  have hu : 5*r.a < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hiv : i < 17 := by exact_mod_cast (show (i:ℝ) < 17 by linarith)
  have hl : 0 ≤ (primitiveMean r.a r.w).re := by
    linarith only [r.mean_disk,mul_nonneg r.pos.le (add_nonneg
      (sq_nonneg (primitiveMean r.a r.w).re) (sq_nonneg (primitiveMean r.a r.w).im))]
  refine ⟨i,by omega,?_,?_,?_,?_,?_,?_,rfl,rfl,by change 0 ≤ 15000000000; decide,by decide⟩
  · change val (max 1400000000 (i*2000000000)) ≤ r.a
    rcases max_choice 1400000000 (i*2000000000) with h|h <;>
      rw [h] <;> unfold val <;> push_cast <;> linarith
  · change r.a ≤ val ((i+1)*2000000000)
    unfold val
    push_cast
    linarith
  · simpa [val,start] using hl
  · exact ((Complex.re_le_norm _).trans hm.le).trans (by norm_num [start,val])
  · simp [val,start]
  · exact ((Complex.abs_im_le_norm _).trans hm.le).trans (by norm_num [start,val])

end Borcea.Seven
