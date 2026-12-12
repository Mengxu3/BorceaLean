import Borcea.Batch21I00
import Borcea.Batch21I01
import Borcea.Batch21I02
import Borcea.Batch21I03
import Borcea.Batch21I04

namespace Borcea.Seven.Dense

theorem checked21 {i : Nat} (hl : 1 ≤ i) (hi : i < 22) :
    Solved (Weighted.highStart 21 i) ∨ Move.Solved (Weighted.highStart 21 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK21_1
  | 2 => exact Or.inl partOK21_2
  | 3 => exact Or.inl partOK21_3
  | 4 => exact Or.inl partOK21_4
  | 5 => exact Or.inl partOK21_5
  | 6 => exact Or.inl partOK21_6
  | 7 => exact Or.inr Move.partOK21_7
  | 8 => exact Or.inr Move.partOK21_8
  | 9 => exact Or.inr Move.partOK21_9
  | 10 => exact Or.inr Move.partOK21_10
  | 11 => exact Or.inr Move.partOK21_11
  | 12 => exact Or.inr Move.partOK21_12
  | 13 => exact Or.inr Move.partOK21_13
  | 14 => exact Or.inr Move.partOK21_14
  | 15 => exact Or.inr Move.partOK21_15
  | 16 => exact Or.inr Move.partOK21_16
  | 17 => exact Or.inr Move.partOK21_17
  | 18 => exact Or.inr Move.partOK21_18
  | 19 => exact Or.inr Move.partOK21_19
  | 20 => exact Or.inr Move.partOK21_20
  | 21 => exact Or.inr Move.partOK21_21
  | j+22 => omega

end Borcea.Seven.Dense
