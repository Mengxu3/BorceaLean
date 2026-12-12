import Borcea.NearEngine
/-! A cover is built by cutting one coordinate at a time. Both children
retain the shared edge. The proof for each rectangle is checked with
ordinary natural number computation. -/
namespace Borcea.Near

inductive Certified : Nat → Nat → Nat → Nat → Prop
  | leaf {p q l t : Nat} (b k cap : Nat) (a : List EndpointLeaf)
      (hc : decide (70 ≤ b ∧ b ≤ 200 ∧ k ≤ 60) &&
        integral_check p q l t b k cap && endpoint_check p q l t b k cap a) :
      Certified p q l t
  | scale {p q l t : Nat} (v : Nat) (left : Certified p v l t) (right : Certified v q l t) :
      Certified p q l t
  | centre {p q l t : Nat} (u : Nat) (left : Certified p q l u) (right : Certified p q u t) :
      Certified p q l t
end Borcea.Near
