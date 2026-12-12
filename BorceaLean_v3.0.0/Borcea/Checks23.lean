import Borcea.Batch23I00
import Borcea.Batch23I01
import Borcea.Batch23I02
import Borcea.Batch23I03
import Borcea.Batch23I04

namespace Borcea.Seven.Dense

theorem checked23 {i : Nat} (hl : 1 ≤ i) (hi : i < 23) :
    Solved (Weighted.highStart 23 i) ∨ Move.Solved (Weighted.highStart 23 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK23_1
  | 2 => exact Or.inl partOK23_2
  | 3 => exact Or.inl partOK23_3
  | 4 => exact Or.inl partOK23_4
  | 5 => exact Or.inl partOK23_5
  | 6 => exact Or.inl partOK23_6
  | 7 => exact Or.inr Move.partOK23_7
  | 8 => exact Or.inr Move.partOK23_8
  | 9 => exact Or.inr Move.partOK23_9
  | 10 => exact Or.inr Move.partOK23_10
  | 11 => exact Or.inr Move.partOK23_11
  | 12 => exact Or.inr Move.partOK23_12
  | 13 => exact Or.inr Move.partOK23_13
  | 14 => exact Or.inr Move.partOK23_14
  | 15 => exact Or.inr Move.partOK23_15
  | 16 => exact Or.inr Move.partOK23_16
  | 17 => exact Or.inr Move.partOK23_17
  | 18 => exact Or.inr Move.partOK23_18
  | 19 => exact Or.inr Move.partOK23_19
  | 20 => exact Or.inr Move.partOK23_20
  | 21 => exact Or.inr Move.partOK23_21
  | 22 => exact Or.inr Move.partOK23_22
  | j+23 => omega

end Borcea.Seven.Dense
