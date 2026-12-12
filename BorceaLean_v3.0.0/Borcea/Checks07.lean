import Borcea.Batch07I00
import Borcea.Batch07I01

namespace Borcea.Seven.Weighted

theorem checked7 {i : Nat} (hi : i < 18) :
    Solved (Precise.initial 7 i) ∨ Move.Solved (Precise.initial 7 i) := by
  match i with
  | 0 => exact Or.inl partOK7_0
  | 1 => exact Or.inl partOK7_1
  | 2 => exact Or.inl partOK7_2
  | 3 => exact Or.inl partOK7_3
  | 4 => exact Or.inl partOK7_4
  | 5 => exact Or.inl partOK7_5
  | 6 => exact Or.inl partOK7_6
  | 7 => exact Or.inr Move.partOK7_7
  | 8 => exact Or.inr Move.partOK7_8
  | 9 => exact Or.inr Move.partOK7_9
  | 10 => exact Or.inr Move.partOK7_10
  | 11 => exact Or.inr Move.partOK7_11
  | 12 => exact Or.inr Move.partOK7_12
  | 13 => exact Or.inr Move.partOK7_13
  | 14 => exact Or.inr Move.partOK7_14
  | 15 => exact Or.inr Move.partOK7_15
  | 16 => exact Or.inr Move.partOK7_16
  | 17 => exact Or.inr Move.partOK7_17
  | j+18 => omega

end Borcea.Seven.Weighted
