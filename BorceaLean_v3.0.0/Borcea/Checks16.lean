import Borcea.Batch16I00
import Borcea.Batch16I01
import Borcea.Batch16I02
import Borcea.Batch16I03
import Borcea.Batch16I04

namespace Borcea.Seven.Dense

theorem checked16 {i : Nat} (hl : 1 ≤ i) (hi : i < 21) :
    Solved (Weighted.highStart 16 i) ∨ Move.Solved (Weighted.highStart 16 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK16_1
  | 2 => exact Or.inl partOK16_2
  | 3 => exact Or.inl partOK16_3
  | 4 => exact Or.inl partOK16_4
  | 5 => exact Or.inl partOK16_5
  | 6 => exact Or.inl partOK16_6
  | 7 => exact Or.inr Move.partOK16_7
  | 8 => exact Or.inr Move.partOK16_8
  | 9 => exact Or.inr Move.partOK16_9
  | 10 => exact Or.inr Move.partOK16_10
  | 11 => exact Or.inr Move.partOK16_11
  | 12 => exact Or.inr Move.partOK16_12
  | 13 => exact Or.inr Move.partOK16_13
  | 14 => exact Or.inr Move.partOK16_14
  | 15 => exact Or.inr Move.partOK16_15
  | 16 => exact Or.inr Move.partOK16_16
  | 17 => exact Or.inr Move.partOK16_17
  | 18 => exact Or.inr Move.partOK16_18
  | 19 => exact Or.inr Move.partOK16_19
  | 20 => exact Or.inr Move.partOK16_20
  | j+21 => omega

end Borcea.Seven.Dense
