import Borcea.Batch27I00
import Borcea.Batch27I01
import Borcea.Batch27I02
import Borcea.Batch27I03
import Borcea.Batch27I04
import Borcea.Batch27I05

namespace Borcea.Seven.Dense

theorem checked27 {i : Nat} (hl : 1 ≤ i) (hi : i < 26) :
    Solved (Weighted.highStart 27 i) ∨ Move.Solved (Weighted.highStart 27 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK27_1
  | 2 => exact Or.inl partOK27_2
  | 3 => exact Or.inl partOK27_3
  | 4 => exact Or.inl partOK27_4
  | 5 => exact Or.inl partOK27_5
  | 6 => exact Or.inl partOK27_6
  | 7 => exact Or.inr Move.partOK27_7
  | 8 => exact Or.inr Move.partOK27_8
  | 9 => exact Or.inr Move.partOK27_9
  | 10 => exact Or.inr Move.partOK27_10
  | 11 => exact Or.inr Move.partOK27_11
  | 12 => exact Or.inr Move.partOK27_12
  | 13 => exact Or.inr Move.partOK27_13
  | 14 => exact Or.inr Move.partOK27_14
  | 15 => exact Or.inr Move.partOK27_15
  | 16 => exact Or.inr Move.partOK27_16
  | 17 => exact Or.inr Move.partOK27_17
  | 18 => exact Or.inr Move.partOK27_18
  | 19 => exact Or.inr Move.partOK27_19
  | 20 => exact Or.inr Move.partOK27_20
  | 21 => exact Or.inr Move.partOK27_21
  | 22 => exact Or.inr Move.partOK27_22
  | 23 => exact Or.inr Move.partOK27_23
  | 24 => exact Or.inr Move.partOK27_24
  | 25 => exact Or.inr Move.partOK27_25
  | j+26 => omega

end Borcea.Seven.Dense
