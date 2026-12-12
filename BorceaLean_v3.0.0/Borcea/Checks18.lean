import Borcea.Batch18I00
import Borcea.Batch18I01
import Borcea.Batch18I02
import Borcea.Batch18I03
import Borcea.Batch18I04

namespace Borcea.Seven.Dense

theorem checked18 {i : Nat} (hl : 1 ≤ i) (hi : i < 21) :
    Solved (Weighted.highStart 18 i) ∨ Move.Solved (Weighted.highStart 18 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK18_1
  | 2 => exact Or.inl partOK18_2
  | 3 => exact Or.inl partOK18_3
  | 4 => exact Or.inl partOK18_4
  | 5 => exact Or.inl partOK18_5
  | 6 => exact Or.inl partOK18_6
  | 7 => exact Or.inr Move.partOK18_7
  | 8 => exact Or.inr Move.partOK18_8
  | 9 => exact Or.inr Move.partOK18_9
  | 10 => exact Or.inr Move.partOK18_10
  | 11 => exact Or.inr Move.partOK18_11
  | 12 => exact Or.inr Move.partOK18_12
  | 13 => exact Or.inr Move.partOK18_13
  | 14 => exact Or.inr Move.partOK18_14
  | 15 => exact Or.inr Move.partOK18_15
  | 16 => exact Or.inr Move.partOK18_16
  | 17 => exact Or.inr Move.partOK18_17
  | 18 => exact Or.inr Move.partOK18_18
  | 19 => exact Or.inr Move.partOK18_19
  | 20 => exact Or.inr Move.partOK18_20
  | j+21 => omega

end Borcea.Seven.Dense
