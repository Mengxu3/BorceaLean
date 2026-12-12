import Borcea.QuarticNecessary
import Borcea.QuarticChord
import Borcea.QuarticNarrow
import Borcea.QuarticExclude

/-! # Closed exclusion in degree four

Choose two of the three reflected reciprocals with the largest angle.
The cosine of half their angle determines which estimate applies.
The only finite search is a bisection in two real radii. -/
namespace Borcea.Small.Quartic
noncomputable section

private theorem ordered {x y z : ℂ} (d : Data x y z)
    (ha : dot (dir x) (dir z) ≤ dot (dir x) (dir y))
    (hb : dot (dir x) (dir z) ≤ dot (dir y) (dir z)) : False := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) d.ux.1
  have hy : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) d.uy.1
  have hz : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) d.uz.1
  obtain ⟨hd,hpair⟩ := pair hx d.uy.1 hz d.cost d.prod
  obtain ⟨h,L,hh,hl,he,hproj⟩ := projection (dir_norm hx) (dir_norm hy) (dir_norm hz) hd ha hb
  have hm := hproj ‖x‖ ‖y‖ ‖z‖
  rw [dir_mul hx,dir_mul hy,dir_mul hz] at hm
  have hmean := hm.trans d.mean
  have aux {b : ℂ} (hn : 0 < ‖b‖) (r s : ℝ) :
      ((↑(‖b‖*(1-6*r^2*s^2):ℝ):ℂ)*dir b) = b*(1-6*(r:ℂ)^2*(s:ℂ)^2) := by
    push_cast
    rw [mul_right_comm,dir_mul hn]
  have hs := hproj (‖x‖*(1-6*‖y‖^2*‖z‖^2))
    (‖y‖*(1-6*‖x‖^2*‖z‖^2)) (‖z‖*(1-6*‖x‖^2*‖y‖^2))
  rw [aux hx,aux hy,aux hz,← mul_assoc L] at hs
  have hschur := hs.trans d.schur
  rcases le_total (47/50) h with h₀|h₀
  · exact narrow d.ux.1 d.uy.1 d.uz.1 d.sum h₀ hl hmean hschur
  rw [← he] at hpair
  have hsep : 4*‖x‖*‖z‖*‖y‖^2*(1-h^2) ≤
      (4*‖y‖-1)^2*‖x‖^2*‖z‖^2-‖y‖^2*(‖x‖-‖z‖)^2 := by
    linarith only [hpair]
  obtain ⟨r,hr,hr',hp',hd',hcomb⟩ :=
    quartic_scaled d.ux d.uy d.uz d.prod hh hl hsep hmean hschur
  exact QuarticBisect.exclude hr hr' d.uy hh h₀ hp' hd' hcomb

theorem exclude (r : Residual 3) : False := by
  obtain ⟨x,y,z,d⟩ := necessary r
  rcases le_total (dot (dir x) (dir z)) (dot (dir x) (dir y)) with h|h
  · rcases le_total (dot (dir x) (dir z)) (dot (dir y) (dir z)) with k|k
    · exact ordered d h k
    · exact ordered d.cycle.cycle (by rwa [dot_symm (dir z) (dir y),dot_symm (dir z) (dir x)])
        (by rw [dot_symm (dir z) (dir y)];exact k.trans h)
  · rcases le_total (dot (dir x) (dir y)) (dot (dir y) (dir z)) with k|k
    · exact ordered d.cycle (by rwa [dot_symm (dir y) (dir x)])
        (by rwa [dot_symm (dir y) (dir x),dot_symm (dir z) (dir x)])
    · exact ordered d.cycle.cycle
        (by rw [dot_symm (dir z) (dir y),dot_symm (dir z) (dir x)];exact k.trans h)
        (by rwa [dot_symm (dir z) (dir y)])

end
end Borcea.Small.Quartic
