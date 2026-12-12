import Borcea.Batch29I00
import Borcea.Batch29I01
import Borcea.Batch29I02
import Borcea.Batch29I03
import Borcea.Batch29I04
import Borcea.Batch29I05

namespace Borcea.Seven.Dense

theorem checked29 {i : Nat} (hl : 1 ≤ i) (hi : i < 25) :
    Solved (Weighted.highStart 29 i) ∨ Move.Solved (Weighted.highStart 29 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK29_1
  | 2 => exact Or.inl partOK29_2
  | 3 => exact Or.inl partOK29_3
  | 4 => exact Or.inl partOK29_4
  | 5 => exact Or.inl partOK29_5
  | 6 => exact Or.inl partOK29_6
  | 7 => exact Or.inr Move.partOK29_7
  | 8 => exact Or.inr Move.partOK29_8
  | 9 => exact Or.inr Move.partOK29_9
  | 10 => exact Or.inr Move.partOK29_10
  | 11 => exact Or.inr Move.partOK29_11
  | 12 => exact Or.inr Move.partOK29_12
  | 13 => exact Or.inr Move.partOK29_13
  | 14 => exact Or.inr Move.partOK29_14
  | 15 => exact Or.inr Move.partOK29_15
  | 16 => exact Or.inr Move.partOK29_16
  | 17 => exact Or.inr Move.partOK29_17
  | 18 => exact Or.inr Move.partOK29_18
  | 19 => exact Or.inr Move.partOK29_19
  | 20 => exact Or.inr Move.partOK29_20
  | 21 => exact Or.inr Move.partOK29_21
  | 22 => exact Or.inr Move.partOK29_22
  | 23 => exact Or.inr Move.partOK29_23
  | 24 => exact Or.inr Move.partOK29_24
  | j+25 => omega

end Borcea.Seven.Dense
