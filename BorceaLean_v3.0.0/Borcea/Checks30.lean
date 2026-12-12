import Borcea.Batch30I00
import Borcea.Batch30I01
import Borcea.Batch30I02
import Borcea.Batch30I03
import Borcea.Batch30I04
import Borcea.Batch30I05

namespace Borcea.Seven.Dense

theorem checked30 {i : Nat} (hl : 1 ≤ i) (hi : i < 25) :
    Solved (Weighted.highStart 30 i) ∨ Move.Solved (Weighted.highStart 30 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK30_1
  | 2 => exact Or.inl partOK30_2
  | 3 => exact Or.inl partOK30_3
  | 4 => exact Or.inl partOK30_4
  | 5 => exact Or.inl partOK30_5
  | 6 => exact Or.inl partOK30_6
  | 7 => exact Or.inr Move.partOK30_7
  | 8 => exact Or.inr Move.partOK30_8
  | 9 => exact Or.inr Move.partOK30_9
  | 10 => exact Or.inr Move.partOK30_10
  | 11 => exact Or.inr Move.partOK30_11
  | 12 => exact Or.inr Move.partOK30_12
  | 13 => exact Or.inr Move.partOK30_13
  | 14 => exact Or.inr Move.partOK30_14
  | 15 => exact Or.inr Move.partOK30_15
  | 16 => exact Or.inr Move.partOK30_16
  | 17 => exact Or.inr Move.partOK30_17
  | 18 => exact Or.inr Move.partOK30_18
  | 19 => exact Or.inr Move.partOK30_19
  | 20 => exact Or.inr Move.partOK30_20
  | 21 => exact Or.inr Move.partOK30_21
  | 22 => exact Or.inr Move.partOK30_22
  | 23 => exact Or.inr Move.partOK30_23
  | 24 => exact Or.inr Move.partOK30_24
  | j+25 => omega

end Borcea.Seven.Dense
