import Borcea.NearEngine
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer certificates for the translation and length of the
imaginary component at small radii. -/

namespace Borcea.Near

namespace EndpointLeaf
theorem slope_sound {e : EndpointLeaf} {b : ℕ} (hb : b ≤ 200) (hc : e.slope b = true) :
    let x := (e.x : ℝ)/100
    let y := (e.y : ℝ)/100
    let s := 57/100*x^2+(1-(b:ℝ)/200)*x
    let t := 66/100*(1-(b:ℝ)/200)^2+57/100*y^2
    let h := 114/100*x*y+(1-(b:ℝ)/200)*y
    x^2+y^2 ≤ 1/9 ∧ (s+t+Real.sqrt ((s-t)^2+h^2))/2 ≤ (e.G:ℝ)/1000000 := by
  simp only [slope, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hxy,hs⟩,hh⟩ := hc
  intro x y s t h
  have h₁ : 9*((e.x : ℝ)^2+e.y^2) ≤ 10000 := by exact_mod_cast hxy
  have h₂ : 4000000*s + 4000000*t ≤ 8*(e.G:ℝ) := by
    have hp : (228*(e.x:ℝ)^2 + 200*((200-b:ℕ):ℝ)*e.x) +
        (66*((200-b:ℕ):ℝ)^2 + 228*(e.y:ℝ)^2) ≤ 8*e.G := by exact_mod_cast hs
    rw [Nat.cast_sub hb] at hp
    dsimp [s,t,x,y]
    push_cast at hp
    linarith only [hp]
  have h₃ : 16*(e.G:ℝ)*(4000000*s + 4000000*t) + (4000000*h)^2 ≤
      64*(e.G:ℝ)^2 + 4*(4000000*s)*(4000000*t) := by
    have hp : 16*(e.G:ℝ)*((228*(e.x:ℝ)^2 + 200*((200-b:ℕ):ℝ)*e.x) +
        (66*((200-b:ℕ):ℝ)^2 + 228*(e.y:ℝ)^2)) +
        ((456*(e.x:ℝ)+200*((200-b:ℕ):ℝ))*e.y)^2 ≤
        64*(e.G:ℝ)^2+4*(228*(e.x:ℝ)^2 + 200*((200-b:ℕ):ℝ)*e.x) *
        (66*((200-b:ℕ):ℝ)^2 + 228*(e.y:ℝ)^2) := by exact_mod_cast hh
    rw [Nat.cast_sub hb] at hp
    push_cast at hp
    dsimp [s,t,h,x,y]
    linarith only [hp]
  constructor
  · dsimp [x,y]
    linarith only [h₁]
  · suffices Real.sqrt ((s-t)^2+h^2) ≤ 2*(e.G:ℝ)/1000000 - (s+t) by linarith
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [h₂,h₃]

theorem norm_bound {t : ℕ} {u j : ℝ} {e : EndpointLeaf}
    (hu : 0 ≤ u) (hu' : u ≤ (t : ℝ)/10000) (hj : 0 ≤ j)
    (h : 25000 ≤ e.v ∨ (t^2+e.right^2 ≤ e.v^2 ∧ j ≤ (e.right : ℝ)/10000)) :
    min (5/2) (Real.sqrt (u^2+j^2)) ≤ (e.v:ℝ)/10000 := by
  rcases h with h|⟨h,hj'⟩
  · have h' : (25000:ℝ) ≤ e.v := by exact_mod_cast h
    exact (min_le_left _ _).trans (by linarith)
  · have h' : (t:ℝ)^2+(e.right:ℝ)^2 ≤ (e.v:ℝ)^2 := by exact_mod_cast h
    refine (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    linarith only [h', pow_le_pow_left₀ hu hu' 2, pow_le_pow_left₀ hj hj' 2]

end EndpointLeaf
end Borcea.Near
