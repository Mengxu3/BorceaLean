import Borcea.Batch12I00
import Borcea.Batch12I01
import Borcea.Batch12I02
import Borcea.Batch12I03

namespace Borcea.Seven.Weighted

theorem checked12 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 12 i) ∨ Move.Solved (Precise.initial 12 i) := by
  match i with
  | 0 => exact Or.inl partOK12_0
  | 1 => exact Or.inl partOK12_1
  | 2 => exact Or.inl partOK12_2
  | 3 => exact Or.inl partOK12_3
  | 4 => exact Or.inl partOK12_4
  | 5 => exact Or.inl partOK12_5
  | 6 => exact Or.inl partOK12_6
  | 7 => exact Or.inr Move.partOK12_7
  | 8 => exact Or.inr Move.partOK12_8
  | 9 => exact Or.inr Move.partOK12_9
  | 10 => exact Or.inr Move.partOK12_10
  | 11 => exact Or.inr Move.partOK12_11
  | 12 => exact Or.inr Move.partOK12_12
  | 13 => exact Or.inr Move.partOK12_13
  | 14 => exact Or.inr Move.partOK12_14
  | 15 => exact Or.inr Move.partOK12_15
  | 16 => exact Or.inr Move.partOK12_16
  | 17 => exact Or.inr Move.partOK12_17
  | 18 => exact Or.inr Move.partOK12_18
  | 19 => exact Or.inr Move.partOK12_19
  | j+20 => omega

end Borcea.Seven.Weighted
