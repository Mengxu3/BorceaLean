import Borcea.CentralMesh
import Borcea.Coverage

/-! # The finite side of the central comparison and the common final test

The unknown degree is absorbed into the rate and into the outer factor.
The certificate only has to supply upper bounds for these quantities.
-/
open Set Real MeasureTheory
namespace Borcea.Central
noncomputable section

variable {m : ℕ} (r : Residual m) {t c h z M : ℝ}

def integrand (r : Residual m) (t h x : ℝ) :=
  |x-h| * partsK r.a r.w t h x * ‖endpointF9 r.a r.w x‖

def initial (r : Residual m) (t c h : ℝ) :=
  (1-t*c)*‖endpointF9 r.a r.w c‖ + (∫ x in (0:ℝ)..c, integrand r t h x)

theorem integrand_le {x K E : ℝ} (hk : partsK r.a r.w t h x ≤ (m:ℝ)*K)
    (hK : 0 ≤ K) (he : (m:ℝ)*‖endpointF9 r.a r.w x‖ ≤ E) :
    integrand r t h x ≤ |x-h| *(K*E) := by
  unfold integrand
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
    (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg (x-h)) hK)]

variable {p : ℕ → ℝ} {k : ℕ}

theorem finite (ht : t*c ≤ 1) (hp : Monotone p) (hp₀ : p 0 = 0) (hpc : p k = c)
    {G₀ : ℝ} (hM : M ≤ m) (hg₀ : 0 ≤ G₀) (hb : Bound r c G₀)
    (G K E : ℕ → ℝ) (hK : ∀ i < k, 0 ≤ K i)
    (hf : ∀ i < k, ∀ x ∈ Icc (p i) (p (i+1)), Bound r x (G i))
    (hk : ∀ i < k, ∀ x ∈ Icc (p i) (p (i+1)), partsK r.a r.w t h x ≤ m*K i)
    (he : ∀ i < k, rate m (G i) ≤ E i) :
    initial r t c h ≤ (1-t*c)*exp (-M*G₀) + trapezoid p k h (fun i => K i*E i) := by
  unfold initial
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ((show ‖endpointF9 r.a r.w c‖ ≤ _ from hb).trans
      (exp_le_exp.mpr ?_)) (sub_nonneg.mpr ht)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hM) hg₀
  · have hmesh := mesh_trapezoid (C := fun i => K i*E i) (f := integrand r t h)
      (k := k) (h := h) hp
      (fun i hi => mul_nonneg (hK i hi)
        ((show 0 ≤ rate m (G i) by unfold rate; positivity).trans (he i hi)))
      (fun i hi x hx => integrand_le r (hk i hi x hx) (hK i hi)
        ((mul_le_mul_of_nonneg_left (hf i hi x hx) (Nat.cast_nonneg _)).trans (he i hi)))
    rwa [hp₀, hpc] at hmesh

theorem comparison (hc : 0 ≤ c) (hc' : c < 1) (hh : 0 ≤ h) (hh' : h < 1)
    (ht : t*c ≤ 1) (hz : c ≤ r.a-z) {B D T E : ℝ}
    (hs : initial r t c h ≤ B) (hd : ‖partsD r.a r.w t h‖ ≤ m*D)
    (hT : m * (∫ x in c..(r.a-z), ‖endpointF9 r.a r.w x‖) ≤ T)
    (hE : endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)‖ ≤ E)
    (htest : B+D*(T+E) < 1) : r.IntegralEstimate := by
  refine ⟨t,c,h,z,hc,hc',hh,hh',ht,hz,lt_of_le_of_lt (add_le_add hs ?_) htest⟩
  have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive_degree
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hd) hm
  have hI : 0 ≤ ∫ x in c..(r.a-z), ‖endpointF9 r.a r.w x‖ :=
    intervalIntegral.integral_nonneg hz fun _ _ => norm_nonneg _
  have hP : 0 ≤ endpointPi9 r.a r.w := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hd (add_nonneg hI (by positivity))).trans ?_
  rw [mul_comm (m:ℝ) D, mul_assoc, mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add hT (le_trans ?_ hE)) hD
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hP (norm_nonneg ((targetPolynomial (r.a:ℂ) r.y).eval (z:ℂ)))]

end
end Borcea.Central
