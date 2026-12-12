import Borcea.Batch15I00
import Borcea.Batch15I01
import Borcea.Batch15I02
import Borcea.Batch15I03

namespace Borcea.Seven.Dense

theorem checked15 {i : Nat} (hl : 1 ≤ i) (hi : i < 21) :
    Solved (Weighted.highStart 15 i) ∨ Move.Solved (Weighted.highStart 15 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK15_1
  | 2 => exact Or.inl partOK15_2
  | 3 => exact Or.inl partOK15_3
  | 4 => exact Or.inl partOK15_4
  | 5 => exact Or.inl partOK15_5
  | 6 => exact Or.inl partOK15_6
  | 7 => exact Or.inr Move.partOK15_7
  | 8 => exact Or.inr Move.partOK15_8
  | 9 => exact Or.inr Move.partOK15_9
  | 10 => exact Or.inr Move.partOK15_10
  | 11 => exact Or.inr Move.partOK15_11
  | 12 => exact Or.inr Move.partOK15_12
  | 13 => exact Or.inr Move.partOK15_13
  | 14 => exact Or.inr Move.partOK15_14
  | 15 => exact Or.inr Move.partOK15_15
  | 16 => exact Or.inr Move.partOK15_16
  | 17 => exact Or.inr Move.partOK15_17
  | 18 => exact Or.inr Move.partOK15_18
  | 19 => exact Or.inr Move.partOK15_19
  | 20 => exact Or.inr Move.partOK15_20
  | j+21 => omega

end Borcea.Seven.Dense
