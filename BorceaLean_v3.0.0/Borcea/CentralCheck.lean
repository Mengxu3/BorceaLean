import Borcea.CentralCheckCode
import Borcea.CentralPrefix
import Borcea.CentralTail
import Borcea.CentralEndpoint
import Borcea.CentralKernel
import Borcea.CentralCoverSound

/-! Correctness of the finite central comparison. -/

namespace Borcea.Central.Box

private theorem score {B D T E : ℕ} (h : B*S + D*(T+E) < S*S) :
    val B + val D * (val T + val E) < 1 := by
  have hu : (B:ℝ)*10000000000 + D*(T+(E:ℝ)) < 10000000000*10000000000 := by
    unfold S at h
    exact_mod_cast h
  unfold val
  linarith only [hu]

variable {d : Box} {m : ℕ} {r : Residual m}

theorem band_sound (hd : d.Inside r) {j : ℕ} (u : Band)
    (hj : val j ≤ |(primitiveMean r.a r.w).im|)
    (hJ : |(primitiveMean r.a r.w).im| ≤ val u.J)
    (hok : d.bandOK j u = true) : r.IntegralEstimate := by
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hz,hc,hh⟩,he⟩,hp⟩,ht⟩,hs⟩ := hok
  have hc' : val u.c < 1 := by
    have h₁ : (u.c:ℝ) ≤ 8000000000 := by exact_mod_cast hc
    unfold val
    linarith only [h₁]
  have hh' : val u.h < 1 := by
    have h₁ : (u.h:ℝ) ≤ 2000000000 := by exact_mod_cast hh
    unfold val
    linarith only [h₁]
  have htc : d.t r * val u.c ≤ 1 :=
    (mul_le_of_le_one_left (vnonneg _) (t_bound hd).2).trans hc'.le
  have hcz : val u.c ≤ r.a - val u.endpoint.z := by
    rw [le_sub_iff_add_le, ← vadd]
    exact le_trans (by unfold val; gcongr) hd.a
  exact comparison r (vnonneg _) hc' (vnonneg _) hh' htc hcz
    (prefix_bound hd (by omega) hc hh hp)
    (D_bound (h₀ := u.h) hd le_rfl le_rfl hh hj hJ)
    (tail_bound hd hz ht) (ep_bound hd hj he) (score hs)

theorem bands_sound (hd : d.Inside r) {j : ℕ} (bs : List Band)
    (hj : val j ≤ |(primitiveMean r.a r.w).im|)
    (hok : d.bandsOK j bs = true) : r.IntegralEstimate := by
  induction bs generalizing j with
  | nil => simp [bandsOK] at hok
  | cons u us ih =>
    rw [bandsOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hok
    rcases le_or_gt |(primitiveMean r.a r.w).im| (val u.J) with hu|hu
    · exact band_sound hd u hj hu hok.1
    rcases hok.2 with h|h
    · have he : val d.imax ≤ val u.J := by unfold val;gcongr
      exact False.elim ((not_lt_of_ge ((imax_bound hd).trans he)) hu)
    exact ih hu.le h

theorem test_sound (hd : d.Inside r) (w : Witness) (h : d.test w = true) :
    r.IntegralEstimate := by
  cases w with
  | tilt e => exact False.elim (tilt_sound hd (e := e) h)
  | bands bs => exact bands_sound hd (j := 0) bs (by simp [val]) h

end Borcea.Central.Box
