import Borcea.Batch25I00
import Borcea.Batch25I01
import Borcea.Batch25I02
import Borcea.Batch25I03
import Borcea.Batch25I04
import Borcea.Batch25I05

namespace Borcea.Seven.Dense

theorem checked25 {i : Nat} (hl : 1 ≤ i) (hi : i < 26) :
    Solved (Weighted.highStart 25 i) ∨ Move.Solved (Weighted.highStart 25 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK25_1
  | 2 => exact Or.inl partOK25_2
  | 3 => exact Or.inl partOK25_3
  | 4 => exact Or.inl partOK25_4
  | 5 => exact Or.inl partOK25_5
  | 6 => exact Or.inl partOK25_6
  | 7 => exact Or.inr Move.partOK25_7
  | 8 => exact Or.inr Move.partOK25_8
  | 9 => exact Or.inr Move.partOK25_9
  | 10 => exact Or.inr Move.partOK25_10
  | 11 => exact Or.inr Move.partOK25_11
  | 12 => exact Or.inr Move.partOK25_12
  | 13 => exact Or.inr Move.partOK25_13
  | 14 => exact Or.inr Move.partOK25_14
  | 15 => exact Or.inr Move.partOK25_15
  | 16 => exact Or.inr Move.partOK25_16
  | 17 => exact Or.inr Move.partOK25_17
  | 18 => exact Or.inr Move.partOK25_18
  | 19 => exact Or.inr Move.partOK25_19
  | 20 => exact Or.inr Move.partOK25_20
  | 21 => exact Or.inr Move.partOK25_21
  | 22 => exact Or.inr Move.partOK25_22
  | 23 => exact Or.inr Move.partOK25_23
  | 24 => exact Or.inr Move.partOK25_24
  | 25 => exact Or.inr Move.partOK25_25
  | j+26 => omega

end Borcea.Seven.Dense
