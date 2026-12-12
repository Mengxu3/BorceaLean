import Borcea.TurnEndpoint
import Borcea.TurnStrict

namespace Borcea.Seven.Turn.Dir
open Central

theorem contra {m : ℕ} {d : Region} {r : Residual m} (hd : d.Fits r)
    (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10) {e : Ep} {v : Dir}
    (h : v.check d e = true) : False := by
  have h' := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hD,hN,heq⟩,he⟩,_⟩ := h'
  have hv : v.Good := ⟨hD,hN,heq⟩
  exact contra_of_endpoint hd hn hv h (endpoint_product hd hv he)

end Borcea.Seven.Turn.Dir
