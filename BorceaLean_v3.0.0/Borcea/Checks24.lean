import Borcea.Batch24I00
import Borcea.Batch24I01
import Borcea.Batch24I02
import Borcea.Batch24I03
import Borcea.Batch24I04
import Borcea.Batch24I05

namespace Borcea.Seven.Dense

theorem checked24 {i : Nat} (hl : 1 ≤ i) (hi : i < 26) :
    Solved (Weighted.highStart 24 i) ∨ Move.Solved (Weighted.highStart 24 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK24_1
  | 2 => exact Or.inl partOK24_2
  | 3 => exact Or.inl partOK24_3
  | 4 => exact Or.inl partOK24_4
  | 5 => exact Or.inl partOK24_5
  | 6 => exact Or.inl partOK24_6
  | 7 => exact Or.inr Move.partOK24_7
  | 8 => exact Or.inr Move.partOK24_8
  | 9 => exact Or.inr Move.partOK24_9
  | 10 => exact Or.inr Move.partOK24_10
  | 11 => exact Or.inr Move.partOK24_11
  | 12 => exact Or.inr Move.partOK24_12
  | 13 => exact Or.inr Move.partOK24_13
  | 14 => exact Or.inr Move.partOK24_14
  | 15 => exact Or.inr Move.partOK24_15
  | 16 => exact Or.inr Move.partOK24_16
  | 17 => exact Or.inr Move.partOK24_17
  | 18 => exact Or.inr Move.partOK24_18
  | 19 => exact Or.inr Move.partOK24_19
  | 20 => exact Or.inr Move.partOK24_20
  | 21 => exact Or.inr Move.partOK24_21
  | 22 => exact Or.inr Move.partOK24_22
  | 23 => exact Or.inr Move.partOK24_23
  | 24 => exact Or.inr Move.partOK24_24
  | 25 => exact Or.inr Move.partOK24_25
  | j+26 => omega

end Borcea.Seven.Dense
