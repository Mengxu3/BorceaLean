import Borcea.Batch13I00
import Borcea.Batch13I01
import Borcea.Batch13I02
import Borcea.Batch13I03

namespace Borcea.Seven.Weighted

theorem checked13 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 13 i) ∨ Move.Solved (Precise.initial 13 i) := by
  match i with
  | 0 => exact Or.inl partOK13_0
  | 1 => exact Or.inl partOK13_1
  | 2 => exact Or.inl partOK13_2
  | 3 => exact Or.inl partOK13_3
  | 4 => exact Or.inl partOK13_4
  | 5 => exact Or.inl partOK13_5
  | 6 => exact Or.inl partOK13_6
  | 7 => exact Or.inr Move.partOK13_7
  | 8 => exact Or.inr Move.partOK13_8
  | 9 => exact Or.inr Move.partOK13_9
  | 10 => exact Or.inr Move.partOK13_10
  | 11 => exact Or.inr Move.partOK13_11
  | 12 => exact Or.inr Move.partOK13_12
  | 13 => exact Or.inr Move.partOK13_13
  | 14 => exact Or.inr Move.partOK13_14
  | 15 => exact Or.inr Move.partOK13_15
  | 16 => exact Or.inr Move.partOK13_16
  | 17 => exact Or.inr Move.partOK13_17
  | 18 => exact Or.inr Move.partOK13_18
  | 19 => exact Or.inr Move.partOK13_19
  | j+20 => omega

end Borcea.Seven.Weighted
