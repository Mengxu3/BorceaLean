import Borcea.Batch09I00
import Borcea.Batch09I01
import Borcea.Batch09I02

namespace Borcea.Seven.Weighted

theorem checked9 {i : Nat} (hi : i < 20) :
    Solved (Precise.initial 9 i) ∨ Move.Solved (Precise.initial 9 i) := by
  match i with
  | 0 => exact Or.inl partOK9_0
  | 1 => exact Or.inl partOK9_1
  | 2 => exact Or.inl partOK9_2
  | 3 => exact Or.inl partOK9_3
  | 4 => exact Or.inl partOK9_4
  | 5 => exact Or.inl partOK9_5
  | 6 => exact Or.inl partOK9_6
  | 7 => exact Or.inr Move.partOK9_7
  | 8 => exact Or.inr Move.partOK9_8
  | 9 => exact Or.inr Move.partOK9_9
  | 10 => exact Or.inr Move.partOK9_10
  | 11 => exact Or.inr Move.partOK9_11
  | 12 => exact Or.inr Move.partOK9_12
  | 13 => exact Or.inr Move.partOK9_13
  | 14 => exact Or.inr Move.partOK9_14
  | 15 => exact Or.inr Move.partOK9_15
  | 16 => exact Or.inr Move.partOK9_16
  | 17 => exact Or.inr Move.partOK9_17
  | 18 => exact Or.inr Move.partOK9_18
  | 19 => exact Or.inr Move.partOK9_19
  | j+20 => omega

end Borcea.Seven.Weighted
