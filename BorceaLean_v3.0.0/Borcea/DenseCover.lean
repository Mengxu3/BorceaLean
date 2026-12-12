import Borcea.PreciseCover
import Borcea.DenseLift
import Borcea.SevenRunCover

/-! A single subdivision argument for both sorts of numerical leaves. -/
namespace Borcea.Seven
open Central
variable {m : ℕ} {r : Residual m} {d : Region}

namespace Dense
theorem run_sound
    (leaf : ∀ {d : Region}, d.Fits r → ∀ {β : ℕ} {e : Ep} {u : Node} {ts : List Sample},
      check d β e u ts = true → False)
    (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    {t : Run} (h : runcheck d t = true) : False := by
  induction t generalizing d with
  | «omit» => exact no_skip hd hn h
  | leaf b e u ts =>
    rw [runcheck] at h
    exact leaf hd h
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

end Dense
end Borcea.Seven
