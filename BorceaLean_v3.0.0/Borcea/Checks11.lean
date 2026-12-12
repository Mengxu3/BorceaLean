import Borcea.Batch11I00
import Borcea.Batch11I01
import Borcea.Batch11I02
import Borcea.Batch11I03

namespace Borcea.Seven.Weighted

theorem checked11 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 11 i) ∨ Move.Solved (Precise.initial 11 i) := by
  match i with
  | 0 => exact Or.inl partOK11_0
  | 1 => exact Or.inl partOK11_1
  | 2 => exact Or.inl partOK11_2
  | 3 => exact Or.inl partOK11_3
  | 4 => exact Or.inl partOK11_4
  | 5 => exact Or.inl partOK11_5
  | 6 => exact Or.inl partOK11_6
  | 7 => exact Or.inr Move.partOK11_7
  | 8 => exact Or.inr Move.partOK11_8
  | 9 => exact Or.inr Move.partOK11_9
  | 10 => exact Or.inr Move.partOK11_10
  | 11 => exact Or.inr Move.partOK11_11
  | 12 => exact Or.inr Move.partOK11_12
  | 13 => exact Or.inr Move.partOK11_13
  | 14 => exact Or.inr Move.partOK11_14
  | 15 => exact Or.inr Move.partOK11_15
  | 16 => exact Or.inr Move.partOK11_16
  | 17 => exact Or.inr Move.partOK11_17
  | 18 => exact Or.inr Move.partOK11_18
  | 19 => exact Or.inr Move.partOK11_19
  | j+20 => omega

end Borcea.Seven.Weighted
