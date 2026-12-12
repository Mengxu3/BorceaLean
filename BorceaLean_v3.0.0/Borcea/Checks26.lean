import Borcea.Batch26I00
import Borcea.Batch26I01
import Borcea.Batch26I02
import Borcea.Batch26I03
import Borcea.Batch26I04
import Borcea.Batch26I05

namespace Borcea.Seven.Dense

theorem checked26 {i : Nat} (hl : 1 ≤ i) (hi : i < 26) :
    Solved (Weighted.highStart 26 i) ∨ Move.Solved (Weighted.highStart 26 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK26_1
  | 2 => exact Or.inl partOK26_2
  | 3 => exact Or.inl partOK26_3
  | 4 => exact Or.inl partOK26_4
  | 5 => exact Or.inl partOK26_5
  | 6 => exact Or.inl partOK26_6
  | 7 => exact Or.inr Move.partOK26_7
  | 8 => exact Or.inr Move.partOK26_8
  | 9 => exact Or.inr Move.partOK26_9
  | 10 => exact Or.inr Move.partOK26_10
  | 11 => exact Or.inr Move.partOK26_11
  | 12 => exact Or.inr Move.partOK26_12
  | 13 => exact Or.inr Move.partOK26_13
  | 14 => exact Or.inr Move.partOK26_14
  | 15 => exact Or.inr Move.partOK26_15
  | 16 => exact Or.inr Move.partOK26_16
  | 17 => exact Or.inr Move.partOK26_17
  | 18 => exact Or.inr Move.partOK26_18
  | 19 => exact Or.inr Move.partOK26_19
  | 20 => exact Or.inr Move.partOK26_20
  | 21 => exact Or.inr Move.partOK26_21
  | 22 => exact Or.inr Move.partOK26_22
  | 23 => exact Or.inr Move.partOK26_23
  | 24 => exact Or.inr Move.partOK26_24
  | 25 => exact Or.inr Move.partOK26_25
  | j+26 => omega

end Borcea.Seven.Dense
