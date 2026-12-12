import Borcea.AffineSupport
import Borcea.Translated

/-! # Interpreting the endpoint rows -/

namespace Borcea.Affine
noncomputable section

def read (x : Nat) : ℝ := (x:ℝ)/A

theorem read_nonneg (x : Nat) : 0 ≤ read x := by unfold read; positivity

private theorem scalar_real {n X H : ℝ} (hn : 2 ≤ n) (hh : 2 ≤ H)
    (h : 105*n*X*(H+1)^8 ≤
      2*(n-1)*H*(105*(H+1)^6+35*(H-1)^2*(H+1)^4+21*(H-1)^4*(H+1)^2+15*(H-1)^6)) :
    n*X*(H-H⁻¹) ≤ (n-1)*Real.log H := by
  have hp : 0 < H := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower (show 1 ≤ H by linarith))
    (by linarith : 0 ≤ n-1))
  unfold poly
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ H-1 by linarith)]

theorem Row.scalar_sound {r : Row} (hn : 2 ≤ r.n) (hh : 2*A ≤ r.H)
    (h : r.scalar = true) :
    r.n * read r.X * (read r.H-(read r.H)⁻¹) ≤ ((r.n:ℝ)-1)*Real.log (read r.H) := by
  have ha : 0 < (A:ℝ) := by norm_num [A]
  have hH : 2*(A:ℝ) ≤ r.H := by exact_mod_cast hh
  apply scalar_real (by exact_mod_cast hn) (by unfold read; exact (le_div_iff₀ ha).mpr hH)
  simp only [scalar, decide_eq_true_eq] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h'
  push_cast [Nat.cast_sub (show 1 ≤ r.n by omega), Nat.cast_sub (show A ≤ r.H by omega)] at h'
  unfold read
  field_simp
  linarith only [h']

def Row.cost (r : Row) : ℝ :=
  read r.X * (3*read r.H/2-read r.B) - read r.x * read r.B/2

def Row.support (r : Row) (z : ℝ) : Prop :=
  DoubleSupport z (read r.x) (read r.y) (read r.X) r.cost
    (read r.t) (read r.L-2) (read r.u-1) (read r.v-1)

private theorem scale₁ (n : Nat) : value (n*167772160000000) = read n := by
  unfold value read
  push_cast
  norm_num [D,A] <;> ring

private theorem scale₂ (n : Nat) : value (n*83886080000000) = read n/2 := by
  unfold value read
  push_cast
  norm_num [D,A] <;> ring

theorem Row.atPoint_sound {r : Row} {z : Nat} {p : Proof} (h : r.atPoint z p = true)
    (ht : r.X ≤ r.t) (hx : r.x*r.x+r.y*r.y ≤ r.X*r.X) (hb : 4*r.B ≤ 3*r.H) :
    r.support (read z) := by
  have hx' : r.x ≤ r.X := by nlinarith
  have hc₁ : 2*r.B ≤ 3*r.H := by omega
  have hc₂ : r.x*r.B ≤ r.X*(3*r.H-2*r.B) := Nat.mul_le_mul hx' (by omega)
  have ht' : read (r.t-r.X) = read r.t - read r.X := by
    unfold read
    rw [Nat.cast_sub ht, sub_div]
  have hc : value (r.L*167772160000000+(r.X*(3*r.H-2*r.B)-r.x*r.B)*8388608) =
      read r.L+r.cost := by
    unfold value cost read
    push_cast [Nat.cast_sub hc₂, Nat.cast_sub hc₁]
    norm_num [D,A] <;> ring
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  intro R d f hR hdf
  have h₁' := Slope.check_sound h₁ hR hdf
  have h₂' := Slope.check_sound h₂ hR hdf
  simp only [first, second, Slope.height, scale₁, scale₂, ht', hc] at h₁' h₂'
  exact ⟨h₁', h₂'.trans_eq (congrArg Real.exp (by ring))⟩

private theorem translate_interval {R d f z u v : ℝ} (hd : d^2+f^2=1)
    (hl : u ≤ z) (hr : z ≤ v) (B : ℝ)
    (hu : Real.sqrt ((R-u*d)^2+u^2*f^2) ≤ B)
    (hv : Real.sqrt ((R-v*d)^2+v^2*f^2) ≤ B) :
    Real.sqrt ((R-z*d)^2+z^2*f^2) ≤ B := by
  have he (t : ℝ) : (R-t*d)^2+t^2*f^2 = R^2+t^2-2*R*t*d := by
    have h : t^2*(d^2+f^2)=t^2 := by rw [hd,mul_one]
    linarith only [h]
  rw [he] at hu hv ⊢
  rcases le_total z (R*d) with h|h
  · exact (Real.sqrt_le_sqrt (by
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*R*d-z-u by linarith)])).trans hu
  · exact (Real.sqrt_le_sqrt (by
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ v+z-2*R*d by linarith)])).trans hv


structure Sound (r : Row) : Prop where
  degree : 2 ≤ r.n
  order : r.z₀ ≤ r.z₁
  dBound : 4*read r.B ≤ 3*read r.H
  scale : 2 ≤ read r.H
  slope : read r.X ≤ read r.t
  norm : (read r.x)^2+(read r.y)^2 ≤ (read r.X)^2
  ratio : r.n * read r.X * (read r.H-(read r.H)⁻¹) ≤ ((r.n:ℝ)-1)*Real.log (read r.H)
  interval : ∀ z, read r.z₀ ≤ z → z ≤ read r.z₁ → r.support z

theorem Row.check_sound {r : Row} {p q : Proof} (h : r.check p q = true) : Sound r := by
  simp only [check, valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn,hz⟩,ht⟩,hx⟩,hh⟩,hb⟩,hs⟩,hq⟩,hp⟩ := h
  have ha : 0 < (A:ℝ) := by norm_num [A]
  refine ⟨hn,hz,?_,?_,?_,?_,scalar_sound hn hh hs,?_⟩
  · have h' : 4*(r.B:ℝ) ≤ 3*r.H := by exact_mod_cast hb
    unfold read
    field_simp
    exact h'
  · exact (le_div_iff₀ ha).mpr (by exact_mod_cast hh)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast ht) ha.le
  · have h' : (r.x:ℝ)*r.x+(r.y:ℝ)*r.y ≤ (r.X:ℝ)*r.X := by exact_mod_cast hx
    unfold read
    field_simp
    linarith only [h']
  · have hu := atPoint_sound hq ht hx hb
    have hl : r.support (read r.z₀) := hp.elim (fun h => h.symm ▸ hu)
      (fun h => atPoint_sound h ht hx hb)
    intro z hz₀ hz₁ R d f hR hdf
    have hu' := hu R d f hR hdf
    have hl' := hl R d f hR hdf
    exact ⟨translate_interval hdf hz₀ hz₁ _ hl'.1 hu'.1,
      translate_interval hdf hz₀ hz₁ _ hl'.2 hu'.2⟩

end
end Borcea.Affine
