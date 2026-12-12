import Borcea.TranslatedKernel
import Borcea.NearExp
import Borcea.NearEndpointCheck

namespace Borcea.Near.EndpointLeaf

variable {p q t b k cap left : ℕ} {e : EndpointLeaf} {z u j : ℝ}

/-- Select the endpoint of the interval for the scale according to the
sign of the coefficient, after rounding that coefficient upwards. -/
theorem exponent (hz : 0 ≤ z) (hp : (p:ℝ)/1000 ≤ z) (hq : z ≤ (q:ℝ)/1000)
    (ht : u ≤ (t:ℝ)/10000) (hj : (left:ℝ)/10000 ≤ j) :
    1-(b:ℝ)/200*(9/25) + z*((e.G:ℝ)/1000000 -
      (e.x:ℝ)/100*(1-u)-(e.y:ℝ)/100*j) ≤
      ((e.high p q t left:ℝ) - e.low p q t b left)/1000000000 := by
  have hu : (e.G:ℝ)/1000000 - (e.x:ℝ)/100*(1-u)-(e.y:ℝ)/100*j ≤
      ((e.pos t:ℝ) - e.neg left)/1000000 := by
    unfold pos neg
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) e.x),
      mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) e.y)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hu hz) _ |>.trans ?_)
  unfold high low
  push_cast
  unfold weight
  split
  next hh =>
    have hs : (e.neg left:ℝ) ≤ e.pos t := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hs)]
  next hh =>
    have hs : (e.pos t:ℝ) ≤ e.neg left := by exact_mod_cast le_of_not_ge hh
    linarith only [mul_le_mul_of_nonpos_right hp (sub_nonpos.mpr hs)]

private theorem charge {E v : ℕ} (hk : k ≤ 60)
    (hc : b*81*E*(v*(5000-9*k) + 25*k*10000) ≤ cap*625*200*10000*(5000-9*k)) :
    (b:ℝ)/200*(9/25)^2*((v:ℝ)/10000 + ((k:ℝ)/200)/(1-9/25*((k:ℝ)/200))) *
      ((E:ℝ)/1000000000) ≤ (cap:ℝ)/1000000000 := by
  have h : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  have he : (b:ℝ)*81*E*(v*((5000-9*k:ℕ):ℝ)+25*k*10000) ≤
      (cap:ℝ)*625*200*10000*((5000-9*k:ℕ):ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (show 9*k ≤ 5000 by omega)] at he
  push_cast at he
  have hp : 0 < 1-9/25*((k:ℝ)/200) := by linarith
  have hp' : 0 < 5000 - 9*(k:ℝ) := by linarith
  rw [show 1-9/25*((k:ℝ)/200)=(5000 - 9*(k:ℝ))/5000 by ring, div_div_eq_mul_div]
  field_simp
  linarith only [he]

theorem cost_sound (hk : k ≤ 60)
    (hz : 0 ≤ z) (hp : (p:ℝ)/1000 ≤ z) (hq : z ≤ (q:ℝ)/1000)
    (ht : u ≤ (t:ℝ)/10000) (hj : (left:ℝ)/10000 ≤ j)
    (hv : min (5/2) (Real.sqrt (u^2+j^2)) ≤ (e.v:ℝ)/10000)
    (hc : e.cost p q t b k cap left = true) :
    (b:ℝ)/200*(9/25)^2*(min (5/2) (Real.sqrt (u^2+j^2)) +
      ((k:ℝ)/200)/(1-9/25*((k:ℝ)/200))) *
      Real.exp (1-(b:ℝ)/200*(9/25)+z*((e.G:ℝ)/1000000 -
      (e.x:ℝ)/100*(1-u)-(e.y:ℝ)/100*j)) ≤ (cap:ℝ)/1000000000 := by
  simp only [cost, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := (Real.exp_le_exp.mpr (exponent (e := e) (b := b) hz hp hq ht hj)).trans
    (exp_hi_bound hc.1)
  have hk' : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  have hr : 0 < 1-9/25*((k:ℝ)/200) := by linarith
  refine le_trans ?_ (charge hk hc.2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hv _) (by positivity)) he
    (Real.exp_pos _).le (by positivity)

end Borcea.Near.EndpointLeaf

namespace Borcea.Near

theorem endpointCover_sound {p q t b k cap : ℕ} {z u j : ℝ}
    (hk : k ≤ 60) (hz : 0 ≤ z) (hp : (p:ℝ)/1000 ≤ z) (hq : z ≤ (q:ℝ)/1000)
    (hu : 0 ≤ u) (ht : u ≤ (t:ℝ)/10000) {left : ℕ} (hj : (left:ℝ)/10000 ≤ j)
    {a : List EndpointLeaf} (hc : endpointCover p q t b k cap left a = true) :
    ∃ e : EndpointLeaf, e.slope b = true ∧
    (b:ℝ)/200*(9/25)^2*(min (5/2) (Real.sqrt (u^2+j^2)) +
      ((k:ℝ)/200)/(1-9/25*((k:ℝ)/200))) *
      Real.exp (1-(b:ℝ)/200*(9/25)+z*((e.G:ℝ)/1000000 -
      (e.x:ℝ)/100*(1-u)-(e.y:ℝ)/100*j)) ≤ (cap:ℝ)/1000000000 := by
  induction a generalizing left with
  | nil => simp [endpointCover] at hc
  | cons e es ih =>
    simp only [endpointCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hs,hc⟩,hr⟩ := hc
    have hj' : 0 ≤ j := le_trans (by positivity) hj
    rcases hr with hr|⟨hr,hr'⟩
    · exact ⟨e, hs, EndpointLeaf.cost_sound hk hz hp hq ht hj
        (EndpointLeaf.norm_bound hu ht hj' (Or.inl hr)) hc⟩
    · rcases le_total j ((e.right:ℝ)/10000) with h|h
      · exact ⟨e, hs, EndpointLeaf.cost_sound hk hz hp hq ht hj
          (EndpointLeaf.norm_bound hu ht hj' (Or.inr ⟨hr,h⟩)) hc⟩
      · exact ih h hr'

end Borcea.Near


namespace Borcea.Near

theorem endpoint_sound {m : ℕ} (r : Residual m) (ha : r.a ≤ 9/25) (hm : 31 ≤ m)
    (hR : ‖primitiveMean r.a r.w‖ ≤ 9/10) {p q l t b k cap : ℕ}
    (hp : (p:ℝ)/1000 ≤ (m:ℝ)*r.a^2) (hq : (m:ℝ)*r.a^2 ≤ (q:ℝ)/1000)
    (hl : (l:ℝ)/10000 ≤ (primitiveMean r.a r.w).re/r.a)
    (ht : (primitiveMean r.a r.w).re/r.a ≤ (t:ℝ)/10000)
    (hb : 70 ≤ b) (hb' : b ≤ 200) (hk : k ≤ 60)
    {a : List EndpointLeaf} (hc : endpoint_check p q l t b k cap a = true) :
    ‖partsD r.a r.w 0 (r.a*((k:ℝ)/200))‖ *
      (endpointPi9 r.a r.w * ‖(targetPolynomial (r.a:ℂ) r.y).eval
        (((r.a*(1-(b:ℝ)/200):ℝ)):ℂ)‖ / ((m:ℝ)+1)) ≤
      (cap:ℝ)/1000000000 := by
  have hpos := r.pos
  have hj : ((0:ℕ):ℝ)/10000 ≤ |(primitiveMean r.a r.w).im|/r.a := by
    simp only [Nat.cast_zero, zero_div]
    positivity
  obtain ⟨e,hs,he⟩ := endpointCover_sound hk (by positivity) hp hq
    (le_trans (by positivity) hl) ht hj hc
  obtain ⟨hxy,hG⟩ := EndpointLeaf.slope_sound hb' hs
  have h₁ : (70:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : (b:ℝ) ≤ 200 := by exact_mod_cast hb'
  have h₃ : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  refine le_trans ?_ he
  exact r.near_endpoint_D (b := (b:ℝ)/200) (k := (k:ℝ)/200) (x := (e.x:ℝ)/100)
    (y := (e.y:ℝ)/100) (G := (e.G:ℝ)/1000000) ha hm hR (by linarith) (by linarith)
    (by positivity) (by linarith) (by positivity) (by positivity) hxy hG

end Borcea.Near
