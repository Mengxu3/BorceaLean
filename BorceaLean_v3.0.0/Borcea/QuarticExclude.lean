import Borcea.QuarticBisectSound
import Borcea.QuarticScaled


/-!
# Quartics

Pass from the three reciprocal radii to two, then check the remaining
inequalities using only integer arithmetic on the scaled square.
-/

namespace Borcea.Small
noncomputable section

namespace QuarticBisect

theorem exclude {s v h : ℝ} (hs : 1/4 ≤ s) (hs' : s ≤ 1)
    (hv : 1/4 ≤ v ∧ v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 47/50)
    (hp : 4*v*s^2 ≤ 1) (hd : 4*v^2*(1-h^2) ≤ (4*v-1)^2*s^2)
    (hcomb : ∀ z : ℝ, 1 ≤ z → 6*s^2*v^2 ≤ z → 6*s^4 ≤ z →
       h*(2*s*(z-6*s^2*v^2)+v*(z-6*s^4)) ≤ 1-(4*v*s^2)^2 + 57/40*(z-1)) : False := by
  have p : Possible (N:ℝ) ((N:ℝ)*s) ((N:ℝ)*v) h := by
    norm_num [N]
    refine ⟨by norm_num,by linarith,by linarith [hv.1],hh,hh',?_,?_,?_⟩
    · linarith only [hp]
    · linarith only [hd]
    · intro z hz hp' hq'
      have ht := hcomb (z/2048^4) (by linarith only [hz]) (by linarith only [hp'])
        (by linarith only [hq'])
      linarith only [ht]
  exact impossible p (mul_le_of_le_one_right (by norm_num [N]) hs')
    (mul_le_of_le_one_right (by norm_num [N]) hv.2)

end QuarticBisect

end
end Borcea.Small
