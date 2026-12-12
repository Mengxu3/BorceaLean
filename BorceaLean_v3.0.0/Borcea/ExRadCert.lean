import Borcea.ExRadBlock00
import Borcea.ExRadBlock01
import Borcea.ExRadBlock02
import Borcea.ExRadBlock03
import Borcea.ExRadBlock04
import Borcea.ExRadBlock05
import Borcea.ExRadBlock06
import Borcea.ExRadBlock07
import Borcea.ExRadBlock08
import Borcea.ExRadBlock09
import Borcea.ExRadBlock10
import Borcea.ExRadBlock11
import Borcea.ExRadBlock12
import Borcea.ExRadBlock13
import Borcea.ExRadBlock14
import Borcea.ExRadBlock15
import Borcea.ExRadBlock16
import Borcea.ExRadBlock17
import Borcea.ExRadBlock18
import Borcea.ExRadBlock19
import Borcea.ExRadBlock20
import Borcea.ExRadBlock21
import Borcea.ExRadBlock22
import Borcea.ExRadBlock23
import Borcea.ExRadBlock24
import Borcea.ExRadBlock25
import Borcea.ExRadBlock26
import Borcea.ExRadBlock27
import Borcea.ExRadBlock28
import Borcea.ExRadBlock29
import Borcea.ExRadBlock30
import Borcea.ExRadBlock31
import Borcea.ExRadBlock32
import Borcea.ExRadBlock33
import Borcea.ExRadBlock34
import Borcea.ExRadBlock35
import Borcea.ExRadBlock36
import Borcea.ExRadBlock37
import Borcea.ExRadBlock38
import Borcea.ExRadBlock39
import Borcea.ExRadBlock40
import Borcea.ExRadBlock41
import Borcea.ExRadBlock42
import Borcea.ExRadBlock43
import Borcea.ExRadBlock44
import Borcea.ExRadBlock45
import Borcea.ExRadBlock46
namespace Borcea.Exterior.Boundary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h1000001 : check true 0 9 0 22 65536 155648 16384 32768 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000010, h10000011⟩

theorem h100000 : check true 0 9 0 23 65536 155648 0 32768 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000000, h1000001⟩

theorem h10000100100100101 : check true 0 9 0 12 71168 76800 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001001001010, h100001001001001011⟩

theorem h1000010010010010 : check true 0 9 0 13 65536 76800 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100100100100, h10000100100100101⟩

theorem h100001001001001 : check true 0 9 0 14 65536 76800 0 4096 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010010010, h1000010010010011⟩

theorem h10000100100100 : check true 0 9 0 15 65536 76800 0 4096 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001001000, h100001001001001⟩

theorem h100001001001011001 : check true 0 9 0 11 76800 82432 0 2048 61440 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010010110010, h1000010010010110011⟩

theorem h10000100100101100 : check true 0 9 0 12 76800 82432 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001001011000, h100001001001011001⟩

theorem h100001001001011011 : check true 0 9 0 11 82432 88064 0 2048 61440 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010010110110, h1000010010010110111⟩

theorem h10000100100101101 : check true 0 9 0 12 82432 88064 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001001011010, h100001001001011011⟩

theorem h1000010010010110 : check true 0 9 0 13 76800 88064 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100100101100, h10000100100101101⟩

theorem h100001001001011 : check true 0 9 0 14 76800 88064 0 4096 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010010110, h1000010010010111⟩

theorem h10000100100101 : check true 0 9 0 15 76800 88064 0 4096 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001001010, h100001001001011⟩

theorem h1000010010010 : check true 0 9 0 16 65536 88064 0 4096 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100100100, h10000100100101⟩

theorem h1000010010011 : check true 0 9 0 16 65536 88064 4096 8192 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100100110, h10000100100111⟩

theorem h100001001001 : check true 0 9 0 17 65536 88064 0 8192 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010010, h1000010010011⟩

theorem h10000100100 : check true 0 9 0 18 65536 88064 0 8192 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001000, h100001001001⟩

theorem h1000010010110010 : check true 0 9 0 13 88064 99328 0 2048 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100101100100, h10000100101100101⟩

theorem h100001001011001 : check true 0 9 0 14 88064 99328 0 4096 57344 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010110010, h1000010010110011⟩

theorem h10000100101100 : check true 0 9 0 15 88064 99328 0 4096 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001011000, h100001001011001⟩

theorem h1000010010110 : check true 0 9 0 16 88064 110592 0 4096 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100101100, h10000100101101⟩

theorem h100001001011 : check true 0 9 0 17 88064 110592 0 8192 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010110, h1000010010111⟩

theorem h10000100101 : check true 0 9 0 18 88064 110592 0 8192 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001010, h100001001011⟩

theorem h1000010010 : check true 0 9 0 19 65536 110592 0 8192 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100100, h10000100101⟩

theorem h100001001101 : check true 0 9 0 17 65536 88064 8192 16384 49152 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010011010, h1000010011011⟩

theorem h10000100110 : check true 0 9 0 18 65536 88064 8192 16384 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001001100, h100001001101⟩

theorem h1000010011 : check true 0 9 0 19 65536 110592 8192 16384 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100110, h10000100111⟩

theorem h100001001 : check true 0 9 0 20 65536 110592 0 16384 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010010, h1000010011⟩

theorem h10000100 : check true 0 9 0 21 65536 110592 0 16384 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001000, h100001001⟩

theorem h1000010 : check true 0 9 0 22 65536 155648 0 16384 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000100, h10000101⟩

theorem h100001100 : check true 0 9 0 20 65536 110592 16384 32768 0 32768 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000011000, h1000011001⟩

theorem h10000110100 : check true 0 9 0 18 65536 88064 16384 24576 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001101000, h100001101001⟩

theorem h1000011010 : check true 0 9 0 19 65536 110592 16384 24576 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000110100, h10000110101⟩

theorem h100001101 : check true 0 9 0 20 65536 110592 16384 32768 32768 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000011010, h1000011011⟩

theorem h10000110 : check true 0 9 0 21 65536 110592 16384 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100001100, h100001101⟩

theorem h1000011 : check true 0 9 0 22 65536 155648 16384 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000110, h10000111⟩

theorem h100001 : check true 0 9 0 23 65536 155648 0 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000010, h1000011⟩

theorem h10000 : check true 0 9 0 24 65536 155648 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100000, h100001⟩

theorem h1000 : check true 0 9 0 25 65536 245760 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10000, h10001⟩

theorem h10010001 : check true 0 9 0 21 110592 155648 32768 49152 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100100010, h100100011⟩

theorem h1001000 : check true 0 9 0 22 65536 155648 32768 49152 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10010000, h10010001⟩

theorem h100100 : check true 0 9 0 23 65536 155648 32768 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1001000, h1001001⟩

theorem h10010 : check true 0 9 0 24 65536 155648 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100100, h100101⟩

theorem h10011010000 : check true 0 9 0 18 155648 178176 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110100000, h100110100001⟩

theorem h10011010001 : check true 0 9 0 18 178176 200704 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110100010, h100110100011⟩

theorem h1001101000 : check true 0 9 0 19 155648 200704 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10011010000, h10011010001⟩

theorem h100110100 : check true 0 9 0 20 155648 200704 49152 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1001101000, h1001101001⟩

theorem h10011010 : check true 0 9 0 21 155648 200704 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110100, h100110101⟩

theorem h1001101101001 : check true 0 9 0 16 200704 223232 61440 65536 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10011011010010, h10011011010011⟩

theorem h100110110100 : check true 0 9 0 17 200704 223232 57344 65536 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1001101101000, h1001101101001⟩

theorem h10011011010 : check true 0 9 0 18 200704 223232 57344 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110110100, h100110110101⟩

theorem h1001101101 : check true 0 9 0 19 200704 245760 57344 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10011011010, h10011011011⟩

theorem h100110110 : check true 0 9 0 20 200704 245760 49152 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1001101100, h1001101101⟩

theorem h10011011 : check true 0 9 0 21 200704 245760 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110110, h100110111⟩

theorem h1001101 : check true 0 9 0 22 155648 245760 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10011010, h10011011⟩

theorem h100110 : check true 0 9 0 23 155648 245760 32768 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1001100, h1001101⟩

theorem h10011 : check true 0 9 0 24 155648 245760 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100110, h100111⟩

theorem h1001 : check true 0 9 0 25 65536 245760 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10010, h10011⟩

theorem h100 : check true 0 9 0 26 65536 245760 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h1000, h1001⟩

theorem h10 : check true 0 9 0 27 65536 425984 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h100, h101⟩

theorem h1 : check true 0 9 0 28 65536 786432 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h10, h11⟩

theorem h20000 : check false 9 10 0 24 65536 155648 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h200000, h200001⟩

theorem h2000 : check false 9 10 0 25 65536 245760 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h20000, h20001⟩

theorem h200100 : check false 9 10 0 23 65536 155648 32768 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h2001000, h2001001⟩

theorem h20010 : check false 9 10 0 24 65536 155648 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h200100, h200101⟩

theorem h2001 : check false 9 10 0 25 65536 245760 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h20010, h20011⟩

theorem h200 : check false 9 10 0 26 65536 245760 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h2000, h2001⟩

theorem h20 : check false 9 10 0 27 65536 425984 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h200, h201⟩

theorem h2 : check false 9 10 0 28 65536 786432 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h20, h21⟩

theorem h30000110 : check false 10 15 3 21 65536 110592 16384 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300001100, h300001101⟩

theorem h3000011 : check false 10 15 3 22 65536 155648 16384 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30000110, h30000111⟩

theorem h300001 : check false 10 15 3 23 65536 155648 0 32768 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3000010, h3000011⟩

theorem h30000 : check false 10 15 3 24 65536 155648 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300000, h300001⟩

theorem h3000 : check false 10 15 3 25 65536 245760 0 32768 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30000, h30001⟩

theorem h3001000001 : check false 10 15 3 19 65536 110592 40960 49152 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010000010, h30010000011⟩

theorem h300100000 : check false 10 15 3 20 65536 110592 32768 49152 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001000000, h3001000001⟩

theorem h3001000010 : check false 10 15 3 19 65536 110592 32768 40960 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010000100, h30010000101⟩

theorem h30010000111 : check false 10 15 3 18 88064 110592 40960 49152 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100001110, h300100001111⟩

theorem h3001000011 : check false 10 15 3 19 65536 110592 40960 49152 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010000110, h30010000111⟩

theorem h300100001 : check false 10 15 3 20 65536 110592 32768 49152 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001000010, h3001000011⟩

theorem h30010000 : check false 10 15 3 21 65536 110592 32768 49152 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100000, h300100001⟩

theorem h3001000 : check false 10 15 3 22 65536 155648 32768 49152 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010000, h30010001⟩

theorem h30010010001011 : check false 10 15 3 15 99328 110592 53248 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100100010110, h300100100010111⟩

theorem h3001001000101 : check false 10 15 3 16 88064 110592 53248 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010001010, h30010010001011⟩

theorem h300100100010 : check false 10 15 3 17 88064 110592 49152 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001000100, h3001001000101⟩

theorem h30010010001101 : check false 10 15 3 15 99328 110592 49152 53248 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100100011010, h300100100011011⟩

theorem h3001001000110 : check false 10 15 3 16 88064 110592 49152 53248 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010001100, h30010010001101⟩

theorem h300100100011110 : check false 10 15 3 14 99328 110592 53248 57344 (-49152) (-40960) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001000111100, h3001001000111101⟩

theorem h30010010001111 : check false 10 15 3 15 99328 110592 53248 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100100011110, h300100100011111⟩

theorem h3001001000111 : check false 10 15 3 16 88064 110592 53248 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010001110, h30010010001111⟩

theorem h300100100011 : check false 10 15 3 17 88064 110592 49152 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001000110, h3001001000111⟩

theorem h30010010001 : check false 10 15 3 18 88064 110592 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100100010, h300100100011⟩

theorem h3001001000 : check false 10 15 3 19 65536 110592 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010000, h30010010001⟩

theorem h300100100 : check false 10 15 3 20 65536 110592 49152 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001000, h3001001001⟩

theorem h3001001010100 : check false 10 15 3 16 88064 110592 49152 53248 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010101000, h30010010101001⟩

theorem h30010010101011 : check false 10 15 3 15 99328 110592 53248 57344 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100101010110, h300100101010111⟩

theorem h3001001010101 : check false 10 15 3 16 88064 110592 53248 57344 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010101010, h30010010101011⟩

theorem h300100101010 : check false 10 15 3 17 88064 110592 49152 57344 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001010100, h3001001010101⟩

theorem h30010010101 : check false 10 15 3 18 88064 110592 49152 57344 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100101010, h300100101011⟩

theorem h3001001010 : check false 10 15 3 19 65536 110592 49152 57344 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010100, h30010010101⟩

theorem h300100101 : check false 10 15 3 20 65536 110592 49152 65536 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001010, h3001001011⟩

theorem h30010010 : check false 10 15 3 21 65536 110592 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100100, h300100101⟩

theorem h3001001100001001 : check false 10 15 3 13 110592 121856 55296 57344 (-65536) (-57344) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000010010, h30010011000010011⟩

theorem h300100110000100 : check false 10 15 3 14 110592 121856 53248 57344 (-65536) (-57344) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100001000, h3001001100001001⟩

theorem h3001001100001011 : check false 10 15 3 13 110592 121856 55296 57344 (-57344) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000010110, h30010011000010111⟩

theorem h300100110000101 : check false 10 15 3 14 110592 121856 53248 57344 (-57344) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100001010, h3001001100001011⟩

theorem h30010011000010 : check false 10 15 3 15 110592 121856 53248 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110000100, h300100110000101⟩

theorem h3001001100001101 : check false 10 15 3 13 121856 133120 55296 57344 (-65536) (-57344) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000011010, h30010011000011011⟩

theorem h300100110000110 : check false 10 15 3 14 121856 133120 53248 57344 (-65536) (-57344) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100001100, h3001001100001101⟩

theorem h300100110000111 : check false 10 15 3 14 121856 133120 53248 57344 (-57344) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100001110, h3001001100001111⟩

theorem h30010011000011 : check false 10 15 3 15 121856 133120 53248 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110000110, h300100110000111⟩

theorem h3001001100001 : check false 10 15 3 16 110592 133120 53248 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000010, h30010011000011⟩

theorem h300100110000 : check false 10 15 3 17 110592 133120 49152 57344 (-65536) (-49152) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100000, h3001001100001⟩

theorem h30010011000110010 : check false 10 15 3 12 110592 116224 55296 57344 (-49152) (-40960) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110001100100, h300100110001100101⟩

theorem h3001001100011001 : check false 10 15 3 13 110592 121856 55296 57344 (-49152) (-40960) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000110010, h30010011000110011⟩

theorem h300100110001100 : check false 10 15 3 14 110592 121856 53248 57344 (-49152) (-40960) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100011000, h3001001100011001⟩

theorem h3001001100011011 : check false 10 15 3 13 110592 121856 55296 57344 (-40960) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000110110, h30010011000110111⟩

theorem h300100110001101 : check false 10 15 3 14 110592 121856 53248 57344 (-40960) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100011010, h3001001100011011⟩

theorem h30010011000110 : check false 10 15 3 15 110592 121856 53248 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110001100, h300100110001101⟩

theorem h3001001100011 : check false 10 15 3 16 110592 133120 53248 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000110, h30010011000111⟩

theorem h300100110001 : check false 10 15 3 17 110592 133120 49152 57344 (-49152) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100010, h3001001100011⟩

theorem h30010011000 : check false 10 15 3 18 110592 133120 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110000, h300100110001⟩

theorem h30010011001 : check false 10 15 3 18 133120 155648 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110010, h300100110011⟩

theorem h3001001100 : check false 10 15 3 19 110592 155648 49152 57344 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011000, h30010011001⟩

theorem h30010011011 : check false 10 15 3 18 133120 155648 57344 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110110, h300100110111⟩

theorem h3001001101 : check false 10 15 3 19 110592 155648 57344 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011010, h30010011011⟩

theorem h300100110 : check false 10 15 3 20 110592 155648 49152 65536 (-65536) (-32768) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001100, h3001001101⟩

theorem h3001001110001 : check false 10 15 3 16 110592 133120 53248 57344 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011100010, h30010011100011⟩

theorem h300100111000 : check false 10 15 3 17 110592 133120 49152 57344 (-32768) (-16384) = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001110000, h3001001110001⟩

theorem h30010011100 : check false 10 15 3 18 110592 133120 49152 57344 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100111000, h300100111001⟩

theorem h3001001110 : check false 10 15 3 19 110592 155648 49152 57344 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010011100, h30010011101⟩

theorem h300100111 : check false 10 15 3 20 110592 155648 49152 65536 (-32768) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001001110, h3001001111⟩

theorem h30010011 : check false 10 15 3 21 110592 155648 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100110, h300100111⟩

theorem h3001001 : check false 10 15 3 22 65536 155648 49152 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010010, h30010011⟩

theorem h300100 : check false 10 15 3 23 65536 155648 32768 65536 (-65536) 0 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001000, h3001001⟩

theorem h3001010000 : check false 10 15 3 19 65536 110592 32768 40960 0 32768 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010100000, h30010100001⟩

theorem h300101000 : check false 10 15 3 20 65536 110592 32768 49152 0 32768 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001010000, h3001010001⟩

theorem h30010100 : check false 10 15 3 21 65536 110592 32768 49152 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300101000, h300101001⟩

theorem h3001010 : check false 10 15 3 22 65536 155648 32768 49152 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010100, h30010101⟩

theorem h300101 : check false 10 15 3 23 65536 155648 32768 65536 0 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3001010, h3001011⟩

theorem h30010 : check false 10 15 3 24 65536 155648 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300100, h300101⟩

theorem h3001 : check false 10 15 3 25 65536 245760 32768 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30010, h30011⟩

theorem h300 : check false 10 15 3 26 65536 245760 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_neg (by decide), if_neg (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h3000, h3001⟩

theorem h30 : check false 10 15 3 27 65536 425984 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h300, h301⟩

theorem h3 : check false 10 15 3 28 65536 786432 0 65536 (-65536) 65536 = true := by
  rw [check,Bool.or_eq_true]
  right
  rw [if_pos (by decide)]
  exact (Bool.and_eq_true _ _).mpr ⟨h30, h31⟩

end Borcea.Exterior.Boundary
