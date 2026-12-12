import Borcea.DenseCover
import Borcea.DenseRule
import Borcea.HighCover

/-! All three parameters are covered by the subdivision tree. Both degree
ranges share the same exclusion theorem and differ only in the starting boxes. -/
namespace Borcea.Seven
variable {m : ℕ} {r : Residual m} {d : Region}

theorem Dense.Solved.excludes (hd : d.Fits r) (hn : ‖primitiveMean r.a r.w‖ ≤ 9/10)
    (hs : Dense.Solved d) : False := by
  obtain ⟨t,ht⟩ := hs
  exact Dense.run_sound (fun hd => Dense.contra hd hn) hd hn ht

end Borcea.Seven
