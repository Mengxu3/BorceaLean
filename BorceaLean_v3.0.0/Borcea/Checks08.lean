import Borcea.Batch08I00
import Borcea.Batch08I01
import Borcea.Batch08I02

namespace Borcea.Seven.Weighted

theorem checked8 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 8 i) ∨ Move.Solved (Precise.initial 8 i) := by
  match i with
  | 0 => exact Or.inl partOK8_0
  | 1 => exact Or.inl partOK8_1
  | 2 => exact Or.inl partOK8_2
  | 3 => exact Or.inl partOK8_3
  | 4 => exact Or.inl partOK8_4
  | 5 => exact Or.inl partOK8_5
  | 6 => exact Or.inl partOK8_6
  | 7 => exact Or.inr Move.partOK8_7
  | 8 => exact Or.inr Move.partOK8_8
  | 9 => exact Or.inr Move.partOK8_9
  | 10 => exact Or.inr Move.partOK8_10
  | 11 => exact Or.inr Move.partOK8_11
  | 12 => exact Or.inr Move.partOK8_12
  | 13 => exact Or.inr Move.partOK8_13
  | 14 => exact Or.inr Move.partOK8_14
  | 15 => exact Or.inr Move.partOK8_15
  | 16 => exact Or.inr Move.partOK8_16
  | 17 => exact Or.inr Move.partOK8_17
  | 18 => exact Or.inr Move.partOK8_18
  | 19 => exact Or.inr Move.partOK8_19
  | j+20 => omega

end Borcea.Seven.Weighted
