import Borcea.Batch14I00
import Borcea.Batch14I01
import Borcea.Batch14I02
import Borcea.Batch14I03

namespace Borcea.Seven.Weighted

theorem checked14 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 14 i) ∨ Move.Solved (Precise.initial 14 i) := by
  match i with
  | 0 => exact Or.inl partOK14_0
  | 1 => exact Or.inl partOK14_1
  | 2 => exact Or.inl partOK14_2
  | 3 => exact Or.inl partOK14_3
  | 4 => exact Or.inl partOK14_4
  | 5 => exact Or.inl partOK14_5
  | 6 => exact Or.inl partOK14_6
  | 7 => exact Or.inr Move.partOK14_7
  | 8 => exact Or.inr Move.partOK14_8
  | 9 => exact Or.inr Move.partOK14_9
  | 10 => exact Or.inr Move.partOK14_10
  | 11 => exact Or.inr Move.partOK14_11
  | 12 => exact Or.inr Move.partOK14_12
  | 13 => exact Or.inr Move.partOK14_13
  | 14 => exact Or.inr Move.partOK14_14
  | 15 => exact Or.inr Move.partOK14_15
  | 16 => exact Or.inr Move.partOK14_16
  | 17 => exact Or.inr Move.partOK14_17
  | 18 => exact Or.inr Move.partOK14_18
  | 19 => exact Or.inr Move.partOK14_19
  | j+20 => omega

end Borcea.Seven.Weighted
