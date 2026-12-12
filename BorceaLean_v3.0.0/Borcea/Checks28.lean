import Borcea.Batch28I00
import Borcea.Batch28I01
import Borcea.Batch28I02
import Borcea.Batch28I03
import Borcea.Batch28I04
import Borcea.Batch28I05

namespace Borcea.Seven.Dense

theorem checked28 {i : Nat} (hl : 1 ≤ i) (hi : i < 26) :
    Solved (Weighted.highStart 28 i) ∨ Move.Solved (Weighted.highStart 28 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK28_1
  | 2 => exact Or.inl partOK28_2
  | 3 => exact Or.inl partOK28_3
  | 4 => exact Or.inl partOK28_4
  | 5 => exact Or.inl partOK28_5
  | 6 => exact Or.inl partOK28_6
  | 7 => exact Or.inr Move.partOK28_7
  | 8 => exact Or.inr Move.partOK28_8
  | 9 => exact Or.inr Move.partOK28_9
  | 10 => exact Or.inr Move.partOK28_10
  | 11 => exact Or.inr Move.partOK28_11
  | 12 => exact Or.inr Move.partOK28_12
  | 13 => exact Or.inr Move.partOK28_13
  | 14 => exact Or.inr Move.partOK28_14
  | 15 => exact Or.inr Move.partOK28_15
  | 16 => exact Or.inr Move.partOK28_16
  | 17 => exact Or.inr Move.partOK28_17
  | 18 => exact Or.inr Move.partOK28_18
  | 19 => exact Or.inr Move.partOK28_19
  | 20 => exact Or.inr Move.partOK28_20
  | 21 => exact Or.inr Move.partOK28_21
  | 22 => exact Or.inr Move.partOK28_22
  | 23 => exact Or.inr Move.partOK28_23
  | 24 => exact Or.inr Move.partOK28_24
  | 25 => exact Or.inr Move.partOK28_25
  | j+26 => omega

end Borcea.Seven.Dense
