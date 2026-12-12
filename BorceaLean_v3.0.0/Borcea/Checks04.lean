import Borcea.Batch04I00
import Borcea.Batch04I01

namespace Borcea.Seven.SmallRun

theorem checked4 {i : Nat} (hl : 1 ≤ i) (hi : i < 18) :
    Solved (SmallRun.initial 4 i) := by
  match i with
  | 0 => omega
  | 1 => exact partOK4_1
  | 2 => exact partOK4_2
  | 3 => exact partOK4_3
  | 4 => exact partOK4_4
  | 5 => exact partOK4_5
  | 6 => exact partOK4_6
  | 7 => exact partOK4_7
  | 8 => exact partOK4_8
  | 9 => exact partOK4_9
  | 10 => exact partOK4_10
  | 11 => exact partOK4_11
  | 12 => exact partOK4_12
  | 13 => exact partOK4_13
  | 14 => exact partOK4_14
  | 15 => exact partOK4_15
  | 16 => exact partOK4_16
  | 17 => exact partOK4_17
  | j+18 => omega

end Borcea.Seven.SmallRun
