import Borcea.Batch05I00
import Borcea.Batch05I01

namespace Borcea.Seven.SmallRun

theorem checked5 {i : Nat} (hl : 1 ≤ i) (hi : i < 20) :
    Solved (SmallRun.initial 5 i) := by
  match i with
  | 0 => omega
  | 1 => exact partOK5_1
  | 2 => exact partOK5_2
  | 3 => exact partOK5_3
  | 4 => exact partOK5_4
  | 5 => exact partOK5_5
  | 6 => exact partOK5_6
  | 7 => exact partOK5_7
  | 8 => exact partOK5_8
  | 9 => exact partOK5_9
  | 10 => exact partOK5_10
  | 11 => exact partOK5_11
  | 12 => exact partOK5_12
  | 13 => exact partOK5_13
  | 14 => exact partOK5_14
  | 15 => exact partOK5_15
  | 16 => exact partOK5_16
  | 17 => exact partOK5_17
  | 18 => exact partOK5_18
  | 19 => exact partOK5_19
  | j+20 => omega

end Borcea.Seven.SmallRun
