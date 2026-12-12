import Borcea.Batch10I00
import Borcea.Batch10I01
import Borcea.Batch10I02
import Borcea.Batch10I03

namespace Borcea.Seven.Weighted

theorem checked10 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 10 i) ∨ Move.Solved (Precise.initial 10 i) := by
  match i with
  | 0 => exact Or.inl partOK10_0
  | 1 => exact Or.inl partOK10_1
  | 2 => exact Or.inl partOK10_2
  | 3 => exact Or.inl partOK10_3
  | 4 => exact Or.inl partOK10_4
  | 5 => exact Or.inl partOK10_5
  | 6 => exact Or.inl partOK10_6
  | 7 => exact Or.inr Move.partOK10_7
  | 8 => exact Or.inr Move.partOK10_8
  | 9 => exact Or.inr Move.partOK10_9
  | 10 => exact Or.inr Move.partOK10_10
  | 11 => exact Or.inr Move.partOK10_11
  | 12 => exact Or.inr Move.partOK10_12
  | 13 => exact Or.inr Move.partOK10_13
  | 14 => exact Or.inr Move.partOK10_14
  | 15 => exact Or.inr Move.partOK10_15
  | 16 => exact Or.inr Move.partOK10_16
  | 17 => exact Or.inr Move.partOK10_17
  | 18 => exact Or.inr Move.partOK10_18
  | 19 => exact Or.inr Move.partOK10_19
  | j+20 => omega

end Borcea.Seven.Weighted
