import Borcea.Batch20I00
import Borcea.Batch20I01
import Borcea.Batch20I02
import Borcea.Batch20I03
import Borcea.Batch20I04

namespace Borcea.Seven.Dense

theorem checked20 {i : Nat} (hl : 1 ≤ i) (hi : i < 22) :
    Solved (Weighted.highStart 20 i) ∨ Move.Solved (Weighted.highStart 20 i) := by
  match i with
  | 0 => omega
  | 1 => exact Or.inl partOK20_1
  | 2 => exact Or.inl partOK20_2
  | 3 => exact Or.inl partOK20_3
  | 4 => exact Or.inl partOK20_4
  | 5 => exact Or.inl partOK20_5
  | 6 => exact Or.inl partOK20_6
  | 7 => exact Or.inr Move.partOK20_7
  | 8 => exact Or.inr Move.partOK20_8
  | 9 => exact Or.inr Move.partOK20_9
  | 10 => exact Or.inr Move.partOK20_10
  | 11 => exact Or.inr Move.partOK20_11
  | 12 => exact Or.inr Move.partOK20_12
  | 13 => exact Or.inr Move.partOK20_13
  | 14 => exact Or.inr Move.partOK20_14
  | 15 => exact Or.inr Move.partOK20_15
  | 16 => exact Or.inr Move.partOK20_16
  | 17 => exact Or.inr Move.partOK20_17
  | 18 => exact Or.inr Move.partOK20_18
  | 19 => exact Or.inr Move.partOK20_19
  | 20 => exact Or.inr Move.partOK20_20
  | 21 => exact Or.inr Move.partOK20_21
  | j+22 => omega

end Borcea.Seven.Dense
