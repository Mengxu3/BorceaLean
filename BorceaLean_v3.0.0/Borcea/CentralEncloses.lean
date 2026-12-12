import Borcea.CentralBox

/-! The elementary support estimates only need the four ends of the
rectangle and the degree range, and work for any degree. -/
namespace Borcea.Central.Box

structure Encloses (d : Box) {m : ℕ} (r : Residual m) : Prop where
  a : val d.a ≤ r.a
  b : r.a ≤ val d.b
  l : val d.l ≤ (primitiveMean r.a r.w).re
  re : (primitiveMean r.a r.w).re ≤ val d.r
  M : d.M ≤ m
  N : m ≤ d.N

theorem Inside.encloses {d : Box} {m : ℕ} {r : Residual m}
    (h : d.Inside r) : d.Encloses r := ⟨h.a,h.b,h.l,h.re,h.M,h.N⟩

end Borcea.Central.Box
