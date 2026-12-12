import Borcea.CentralBoxCode

/-! # Certificate trees for the bounded central region

Closed intervals in the two real variables overlap at a cut. The two
integer intervals meet at consecutive degrees. The type of a terminal
certificate is independent of the subdivision.
-/

namespace Borcea.Central

inductive Tree (A : Type) where
  | leaf (cert : A)
  | a (x : Nat) (left right : Tree A)
  | r (x : Nat) (left right : Tree A)
  | m (x : Nat) (left right : Tree A)

variable {A : Type}

def Tree.check (test : Box → A → Bool) (d : Box) : Tree A → Bool
  | .leaf c => test d c
  | .a x u v =>
    decide (d.a ≤ x ∧ x ≤ d.b) &&
      Tree.check test {d with b := x} u && Tree.check test {d with a := x} v
  | .r x u v =>
    decide (d.l ≤ x ∧ x ≤ d.r) &&
      Tree.check test {d with r := x} u && Tree.check test {d with l := x} v
  | .m x u v =>
    decide (d.M ≤ x ∧ x < d.N) &&
      Tree.check test {d with N := x} u && Tree.check test {d with M := x+1} v

def Box.Solved (d : Box) (test : Box → A → Bool) : Prop :=
  ∃ c : Tree A, Tree.check test d c = true

namespace Box.Solved
variable {d : Box} {x : Nat} {test : Box → A → Bool}

theorem leaf {c : A} (hc : test d c = true) : d.Solved test :=
  ⟨.leaf c,hc⟩

theorem a (hx : d.a ≤ x ∧ x ≤ d.b)
    (hl : ({d with b := x} : Box).Solved test)
    (hr : ({d with a := x} : Box).Solved test) : d.Solved test := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  exact ⟨.a x u v, by rw [Tree.check, decide_eq_true hx, hu, hv]; rfl⟩

theorem r (hx : d.l ≤ x ∧ x ≤ d.r)
    (hl : ({d with r := x} : Box).Solved test)
    (hr : ({d with l := x} : Box).Solved test) : d.Solved test := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  exact ⟨.r x u v, by rw [Tree.check, decide_eq_true hx, hu, hv]; rfl⟩

theorem m (hx : d.M ≤ x ∧ x < d.N)
    (hl : ({d with N := x} : Box).Solved test)
    (hr : ({d with M := x+1} : Box).Solved test) : d.Solved test := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  exact ⟨.m x u v, by rw [Tree.check, decide_eq_true hx, hu, hv]; rfl⟩

end Box.Solved
end Borcea.Central
