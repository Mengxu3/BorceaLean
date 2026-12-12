import Borcea.Batch22I00
import Borcea.Batch22I01
import Borcea.Batch22I02
import Borcea.Batch22I03
import Borcea.Batch22I04

namespace Borcea.Seven.Dense

theorem checked22 {i : Nat} (hl : 1 ≤ i) (hi : i < 23) :
    Solved (Weighted.highStart 22 i) ∨ Move.Solved (Weighted.highStart 22 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK22_1
  | 2 => exact Or.inl partOK22_2
  | 3 => exact Or.inl partOK22_3
  | 4 => exact Or.inl partOK22_4
  | 5 => exact Or.inl partOK22_5
  | 6 => exact Or.inl partOK22_6
  | 7 => exact Or.inr Move.partOK22_7
  | 8 => exact Or.inr Move.partOK22_8
  | 9 => exact Or.inr Move.partOK22_9
  | 10 => exact Or.inr Move.partOK22_10
  | 11 => exact Or.inr Move.partOK22_11
  | 12 => exact Or.inr Move.partOK22_12
  | 13 => exact Or.inr Move.partOK22_13
  | 14 => exact Or.inr Move.partOK22_14
  | 15 => exact Or.inr Move.partOK22_15
  | 16 => exact Or.inr Move.partOK22_16
  | 17 => exact Or.inr Move.partOK22_17
  | 18 => exact Or.inr Move.partOK22_18
  | 19 => exact Or.inr Move.partOK22_19
  | 20 => exact Or.inr Move.partOK22_20
  | 21 => exact Or.inr Move.partOK22_21
  | 22 => exact Or.inr Move.partOK22_22
  | j+23 => omega

end Borcea.Seven.Dense
