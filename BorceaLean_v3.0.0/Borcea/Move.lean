import Borcea.MoveCode
import Borcea.FastMove
import Borcea.SevenRunCover

namespace Borcea.Seven.Move
open Central
variable {m : ℕ} {r : Residual m} {d : Region}

theorem Solved.excludes (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : Solved d) : False := by
  obtain ⟨t,h⟩ := hs
  induction t generalizing d with
  | «omit» => exact no_skip hd hn h
  | leaf b e u ts =>
    change (Nat.ble b 15000000000 && check {d with β := b} e u ts) = true at h
    rw [Bool.and_eq_true,Nat.ble_eq,check_eq] at h
    exact FastMove.contra (d := {d with β := b}) {hd with β := h.1} h.2
  | cutA u v ih jh =>
    change (run {d with b := (d.a+d.b)/2} u && run {d with a := (d.a+d.b)/2} v) = true at h
    rw [Bool.and_eq_true] at h
    rcases le_total r.a (val ((d.a+d.b)/2)) with h₁|h₁
    · exact ih (d := {d with b := (d.a+d.b)/2}) {hd with b := h₁} h.1
    · exact jh (d := {d with a := (d.a+d.b)/2}) {hd with a := h₁} h.2
  | cutL u v ih jh =>
    change (run {d with r := (d.l+d.r)/2} u && run {d with l := (d.l+d.r)/2} v) = true at h
    rw [Bool.and_eq_true] at h
    rcases le_total (primitiveMean r.a r.w).re (val ((d.l+d.r)/2)) with h₁|h₁
    · exact ih (d := {d with r := (d.l+d.r)/2}) {hd with re := h₁} h.1
    · exact jh (d := {d with l := (d.l+d.r)/2}) {hd with l := h₁} h.2
  | cutI u v ih jh =>
    change (run {d with j := (d.i+d.j)/2} u && run {d with i := (d.i+d.j)/2} v) = true at h
    rw [Bool.and_eq_true] at h
    rcases le_total |(primitiveMean r.a r.w).im| (val ((d.i+d.j)/2)) with h₁|h₁
    · exact ih (d := {d with j := (d.i+d.j)/2}) {hd with j := h₁} h.1
    · exact jh (d := {d with i := (d.i+d.j)/2}) {hd with i := h₁} h.2

end Borcea.Seven.Move
