import Borcea.DenseCode
import Borcea.TurnRule
import Borcea.WeightedRule

namespace Borcea.Seven.Dense
open Central

theorem contra {m : ℕ} {d : Region} {r : Residual m} (hd : d.Fits r)
    (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10) {β : ℕ} {e : Ep} {u : Node} {ts : List Sample}
    (h : check d β e u ts = true) : False := by
  rw [check] at h
  split at h
  next hb => exact Weighted.contra (d := {d with β := β}) {hd with β := hb} h
  next => exact Turn.Dir.contra hd hn h

end Borcea.Seven.Dense
