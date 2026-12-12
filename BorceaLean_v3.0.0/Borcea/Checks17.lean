import Borcea.Batch17I00
import Borcea.Batch17I01
import Borcea.Batch17I02
import Borcea.Batch17I03
import Borcea.Batch17I04

namespace Borcea.Seven.Dense

theorem checked17 {i : Nat} (hl : 1 ≤ i) (hi : i < 21) :
    Solved (Weighted.highStart 17 i) ∨ Move.Solved (Weighted.highStart 17 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK17_1
  | 2 => exact Or.inl partOK17_2
  | 3 => exact Or.inl partOK17_3
  | 4 => exact Or.inl partOK17_4
  | 5 => exact Or.inl partOK17_5
  | 6 => exact Or.inl partOK17_6
  | 7 => exact Or.inr Move.partOK17_7
  | 8 => exact Or.inr Move.partOK17_8
  | 9 => exact Or.inr Move.partOK17_9
  | 10 => exact Or.inr Move.partOK17_10
  | 11 => exact Or.inr Move.partOK17_11
  | 12 => exact Or.inr Move.partOK17_12
  | 13 => exact Or.inr Move.partOK17_13
  | 14 => exact Or.inr Move.partOK17_14
  | 15 => exact Or.inr Move.partOK17_15
  | 16 => exact Or.inr Move.partOK17_16
  | 17 => exact Or.inr Move.partOK17_17
  | 18 => exact Or.inr Move.partOK17_18
  | 19 => exact Or.inr Move.partOK17_19
  | 20 => exact Or.inr Move.partOK17_20
  | j+21 => omega

end Borcea.Seven.Dense
