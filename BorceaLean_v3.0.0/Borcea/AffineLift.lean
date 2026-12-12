import Borcea.AffineTable
import Borcea.AffineExtra

/-! Reuse of the endpoint supports at lower degrees. Only the degree,
the radius cutoff and the auxiliary radius change. The second support
has a larger intercept, so both radial partitions remain valid. -/

namespace Borcea.Affine

private theorem cone_mono {p p' q b c d e : Nat} (hle : p ≤ p')
    (hc : cone p q b c d e = true) : cone p' q b c d e = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [cone, Bool.and_eq_true, decide_eq_true_eq, Nat.two_mul,
    Nat.add_mul, Nat.mul_add] at hc ⊢
  have hk := Nat.mul_le_mul_left k hc.1
  rw [Nat.mul_comm p k]
  omega

private theorem node_mono {s : Slope} {L r T U : Nat} (hle : s.L ≤ L)
    (h : s.node r T U = true) : ({s with L := L} : Slope).node r T U = true := by
  exact cone_mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)) _) h

private theorem cell_mono {s : Slope} {L l c : Nat} (hle : s.L ≤ L)
    (h : s.cell l c = true) : ({s with L := L} : Slope).cell l c = true := by
  simp only [Slope.cell, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, node_mono hle h.1.2⟩, node_mono hle h.2⟩

private theorem cover_mono {s : Slope} {L l : Nat} {cs : List Nat} (hle : s.L ≤ L)
    (h : s.cover l cs = true) : ({s with L := L} : Slope).cover l cs = true := by
  induction cs generalizing l with
  | nil => simp [Slope.cover] at h
  | cons c cs ih =>
    simp only [Slope.cover, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨cell_mono hle h.1, h.2.imp_right fun a => ih a⟩

private theorem check_mono {s : Slope} {L : Nat} {cs : List Nat} (hle : s.L ≤ L)
    (h : s.check cs = true) : ({s with L := L} : Slope).check cs = true := by
  simp only [Slope.check, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, cover_mono hle h.2⟩

def Row.change (r : Row) (n B H : Nat) : Row := {r with n, B, H}

def Row.increase (r : Row) (B H : Nat) : Prop :=
  r.X*(3*r.H-2*r.B)-r.x*r.B ≤ r.X*(3*H-2*B)-r.x*B

instance (r : Row) (B H : Nat) : Decidable (r.increase B H) := by
  unfold Row.increase
  infer_instance

private theorem endpoint_mono {r : Row} {n B H z : Nat} {p : Proof} (hle : r.increase B H)
    (h : r.atPoint z p = true) : (r.change n B H).atPoint z p = true := by
  simp only [Row.atPoint, Bool.and_eq_true] at h ⊢
  have he : (r.second z).L ≤ ((r.change n B H).second z).L :=
    Nat.add_le_add_left (Nat.mul_le_mul_right 8388608 hle) _
  exact ⟨h.1, check_mono he h.2⟩

def Certified.extend (c : Certified) (n B H : Nat)
    (h : (c.row.change n B H).valid = true ∧ c.row.increase B H) : Certified :=
  ⟨c.row.change n B H, by
    obtain ⟨p,q,hq⟩ := c.ok
    refine ⟨p,q,?_⟩
    simp only [Row.check,Bool.and_eq_true,Bool.or_eq_true] at hq ⊢
    exact ⟨⟨h.1,endpoint_mono h.2 hq.1.2⟩,hq.2.imp_right fun hp => endpoint_mono h.2 hp⟩⟩

end Borcea.Affine


namespace Borcea.Affine.Table

def row1000 : Certified := row0.extend 4 40000000 57500000 (by decide +kernel)
def row1001 : Certified := row1.extend 4 40000000 57500000 (by decide +kernel)
def row1002 : Certified := row2.extend 4 40000000 57500000 (by decide +kernel)
def row1003 : Certified := row3.extend 4 40000000 57500000 (by decide +kernel)
def row1004 : Certified := row4.extend 4 40000000 57500000 (by decide +kernel)
def row1005 : Certified := row5.extend 4 40000000 57500000 (by decide +kernel)
def row1006 : Certified := row6.extend 4 40000000 57500000 (by decide +kernel)
def row1007 : Certified := row7.extend 4 40000000 57500000 (by decide +kernel)
def row1008 : Certified := row8.extend 4 40000000 57500000 (by decide +kernel)
def row1009 : Certified := row9.extend 4 40000000 57500000 (by decide +kernel)
def row1010 : Certified := row10.extend 4 40000000 57500000 (by decide +kernel)
def row1132 : Certified := row132.extend 4 40000000 57500000 (by decide +kernel)
def row1133 : Certified := row133.extend 4 40000000 57500000 (by decide +kernel)
def row1134 : Certified := row134.extend 4 40000000 57500000 (by decide +kernel)
def row1135 : Certified := row135.extend 4 40000000 57500000 (by decide +kernel)
def row1136 : Certified := row136.extend 4 40000000 57500000 (by decide +kernel)
def row1137 : Certified := row137.extend 4 40000000 57500000 (by decide +kernel)
def row1138 : Certified := row138.extend 4 40000000 57500000 (by decide +kernel)
def row1139 : Certified := row139.extend 4 40000000 57500000 (by decide +kernel)
def row1140 : Certified := row140.extend 4 40000000 57500000 (by decide +kernel)
def row1141 : Certified := row141.extend 4 40000000 57500000 (by decide +kernel)
def row1142 : Certified := row142.extend 4 40000000 57500000 (by decide +kernel)
def row1352 : Certified := row352.extend 4 40000000 57500000 (by decide +kernel)
def row1353 : Certified := row353.extend 4 40000000 57500000 (by decide +kernel)
def row1354 : Certified := row354.extend 4 40000000 57500000 (by decide +kernel)
def row1355 : Certified := row355.extend 4 40000000 57500000 (by decide +kernel)
def row1356 : Certified := row356.extend 4 40000000 57500000 (by decide +kernel)
def row1357 : Certified := row357.extend 4 40000000 57500000 (by decide +kernel)
def row1358 : Certified := row358.extend 4 40000000 57500000 (by decide +kernel)
def row1359 : Certified := row359.extend 4 40000000 57500000 (by decide +kernel)
def row1361 : Certified := row361.extend 4 40000000 57500000 (by decide +kernel)
def row1362 : Certified := row362.extend 4 40000000 57500000 (by decide +kernel)
def row4011 : Certified := row11.extend 5 13700000 24700000 (by decide +kernel)
def row4012 : Certified := row12.extend 5 13661000 24700000 (by decide +kernel)
def row4013 : Certified := row13.extend 5 13547000 24700000 (by decide +kernel)
def row4014 : Certified := row14.extend 5 13362000 24700000 (by decide +kernel)
def row4015 : Certified := row15.extend 5 13112000 24700000 (by decide +kernel)
def row4016 : Certified := row16.extend 5 12807000 24700000 (by decide +kernel)
def row4017 : Certified := row17.extend 5 12457000 24700000 (by decide +kernel)
def row4018 : Certified := row18.extend 5 12071000 24700000 (by decide +kernel)
def row4019 : Certified := row19.extend 5 11660000 24700000 (by decide +kernel)
def row4020 : Certified := row20.extend 5 11233000 24700000 (by decide +kernel)
def row4021 : Certified := row21.extend 5 10800000 24700000 (by decide +kernel)
def row4143 : Certified := row143.extend 5 13700000 24700000 (by decide +kernel)
def row4144 : Certified := row144.extend 5 13661000 24700000 (by decide +kernel)
def row4145 : Certified := row145.extend 5 13547000 24700000 (by decide +kernel)
def row4146 : Certified := row146.extend 5 13362000 24700000 (by decide +kernel)
def row4147 : Certified := row147.extend 5 13112000 24700000 (by decide +kernel)
def row4148 : Certified := row148.extend 5 12807000 24700000 (by decide +kernel)
def row4149 : Certified := row149.extend 5 12457000 24700000 (by decide +kernel)
def row4150 : Certified := row150.extend 5 12071000 24700000 (by decide +kernel)
def row4151 : Certified := row151.extend 5 11660000 24700000 (by decide +kernel)
def row4152 : Certified := row152.extend 5 11233000 24700000 (by decide +kernel)
def row4153 : Certified := row153.extend 5 10800000 24700000 (by decide +kernel)
def row4363 : Certified := row363.extend 5 13700000 24700000 (by decide +kernel)
def row4364 : Certified := row364.extend 5 13661000 24700000 (by decide +kernel)
def row4365 : Certified := row365.extend 5 13547000 24700000 (by decide +kernel)
def row4366 : Certified := row366.extend 5 13362000 24700000 (by decide +kernel)
def row4367 : Certified := row367.extend 5 13112000 24700000 (by decide +kernel)
def row4368 : Certified := row368.extend 5 12807000 24700000 (by decide +kernel)
def row4369 : Certified := row369.extend 5 12457000 24700000 (by decide +kernel)
def row4370 : Certified := row370.extend 5 12071000 24700000 (by decide +kernel)
def row4371 : Certified := row371.extend 5 11660000 24700000 (by decide +kernel)
def row4372 : Certified := row372.extend 5 11233000 24700000 (by decide +kernel)
def row4396 : Certified := row396.extend 5 35170000 52670000 (by decide +kernel)
def row4397 : Certified := row397.extend 5 35085000 52670000 (by decide +kernel)
def row4407 : Certified := row407.extend 5 27010000 40010000 (by decide +kernel)
def row4408 : Certified := row408.extend 5 26942000 40010000 (by decide +kernel)
def row4413 : Certified := row413.extend 5 19800000 29800000 (by decide +kernel)
def row4414 : Certified := row414.extend 5 19751000 29800000 (by decide +kernel)
def row4415 : Certified := row415.extend 5 19608000 29800000 (by decide +kernel)
def row4416 : Certified := row416.extend 5 19378000 29800000 (by decide +kernel)
def row4468 : Certified := row468.extend 5 35170000 52670000 (by decide +kernel)
def row4469 : Certified := row469.extend 5 35085000 52670000 (by decide +kernel)
def row4480 : Certified := row480.extend 5 26942000 40010000 (by decide +kernel)
def row4481 : Certified := row481.extend 5 26745000 40010000 (by decide +kernel)
def row4485 : Certified := row485.extend 5 19800000 29800000 (by decide +kernel)
def row4486 : Certified := row486.extend 5 19751000 29800000 (by decide +kernel)
def row4487 : Certified := row487.extend 5 19608000 29800000 (by decide +kernel)
def row4488 : Certified := row488.extend 5 19378000 29800000 (by decide +kernel)
def row4489 : Certified := row489.extend 5 19069000 29800000 (by decide +kernel)
def row4490 : Certified := row490.extend 5 18695000 29800000 (by decide +kernel)
def row4491 : Certified := row491.extend 5 18269000 29800000 (by decide +kernel)
def row4588 : Certified := row588.extend 5 35170000 52670000 (by decide +kernel)
def row4589 : Certified := row589.extend 5 35085000 52670000 (by decide +kernel)
def row4594 : Certified := row594.extend 5 35115000 52670000 (by decide +kernel)
def row4595 : Certified := row595.extend 5 34957000 52670000 (by decide +kernel)
def row4598 : Certified := row598.extend 5 33977000 52670000 (by decide +kernel)
def row4599 : Certified := row599.extend 5 27010000 40010000 (by decide +kernel)
def row4600 : Certified := row600.extend 5 26942000 40010000 (by decide +kernel)
def row4601 : Certified := row601.extend 5 26745000 40010000 (by decide +kernel)
def row4602 : Certified := row602.extend 5 26431000 40010000 (by decide +kernel)
def row4604 : Certified := row604.extend 5 25531000 40010000 (by decide +kernel)
def row4605 : Certified := row605.extend 5 19800000 29800000 (by decide +kernel)
def row4606 : Certified := row606.extend 5 19751000 29800000 (by decide +kernel)
def row4607 : Certified := row607.extend 5 19608000 29800000 (by decide +kernel)
def row4608 : Certified := row608.extend 5 19378000 29800000 (by decide +kernel)
def row4609 : Certified := row609.extend 5 19069000 29800000 (by decide +kernel)
def row4610 : Certified := row610.extend 5 18695000 29800000 (by decide +kernel)
def row4611 : Certified := row611.extend 5 18269000 29800000 (by decide +kernel)
def row5011 : Certified := row11.extend 6 17270000 28270000 (by decide +kernel)
def row5012 : Certified := row12.extend 6 17255000 28270000 (by decide +kernel)
def row5013 : Certified := row13.extend 6 17211000 28270000 (by decide +kernel)
def row5014 : Certified := row14.extend 6 17140000 28270000 (by decide +kernel)
def row5015 : Certified := row15.extend 6 17044000 28270000 (by decide +kernel)
def row5016 : Certified := row16.extend 6 16926000 28270000 (by decide +kernel)
def row5017 : Certified := row17.extend 6 16792000 28270000 (by decide +kernel)
def row5018 : Certified := row18.extend 6 16643000 28270000 (by decide +kernel)
def row5019 : Certified := row19.extend 6 16485000 28270000 (by decide +kernel)
def row5020 : Certified := row20.extend 6 16321000 28270000 (by decide +kernel)
def row5021 : Certified := row21.extend 6 16155000 28270000 (by decide +kernel)
def row5022 : Certified := row22.extend 6 9600000 21100000 (by decide +kernel)
def row5024 : Certified := row24.extend 6 9392000 21100000 (by decide +kernel)
def row5025 : Certified := row25.extend 6 9142000 21100000 (by decide +kernel)
def row5027 : Certified := row27.extend 6 8405000 21100000 (by decide +kernel)
def row5028 : Certified := row28.extend 6 7948000 21100000 (by decide +kernel)
def row5029 : Certified := row29.extend 6 7452000 21100000 (by decide +kernel)
def row5030 : Certified := row30.extend 6 6931000 21100000 (by decide +kernel)
def row5031 : Certified := row31.extend 6 6400000 21100000 (by decide +kernel)
def row5143 : Certified := row143.extend 6 17270000 28270000 (by decide +kernel)
def row5144 : Certified := row144.extend 6 17255000 28270000 (by decide +kernel)
def row5145 : Certified := row145.extend 6 17211000 28270000 (by decide +kernel)
def row5146 : Certified := row146.extend 6 17140000 28270000 (by decide +kernel)
def row5147 : Certified := row147.extend 6 17044000 28270000 (by decide +kernel)
def row5148 : Certified := row148.extend 6 16926000 28270000 (by decide +kernel)
def row5149 : Certified := row149.extend 6 16792000 28270000 (by decide +kernel)
def row5150 : Certified := row150.extend 6 16643000 28270000 (by decide +kernel)
def row5151 : Certified := row151.extend 6 16485000 28270000 (by decide +kernel)
def row5152 : Certified := row152.extend 6 16321000 28270000 (by decide +kernel)
def row5153 : Certified := row153.extend 6 16155000 28270000 (by decide +kernel)
def row5156 : Certified := row156.extend 6 9392000 21100000 (by decide +kernel)
def row5157 : Certified := row157.extend 6 9142000 21100000 (by decide +kernel)
def row5159 : Certified := row159.extend 6 8405000 21100000 (by decide +kernel)
def row5160 : Certified := row160.extend 6 7948000 21100000 (by decide +kernel)
def row5161 : Certified := row161.extend 6 7452000 21100000 (by decide +kernel)
def row5163 : Certified := row163.extend 6 6400000 21100000 (by decide +kernel)
def row5363 : Certified := row363.extend 6 17270000 28270000 (by decide +kernel)
def row5364 : Certified := row364.extend 6 17255000 28270000 (by decide +kernel)
def row5365 : Certified := row365.extend 6 17211000 28270000 (by decide +kernel)
def row5366 : Certified := row366.extend 6 17140000 28270000 (by decide +kernel)
def row5367 : Certified := row367.extend 6 17044000 28270000 (by decide +kernel)
def row5368 : Certified := row368.extend 6 16926000 28270000 (by decide +kernel)
def row5369 : Certified := row369.extend 6 16792000 28270000 (by decide +kernel)
def row5370 : Certified := row370.extend 6 16643000 28270000 (by decide +kernel)
def row5371 : Certified := row371.extend 6 16485000 28270000 (by decide +kernel)
def row5372 : Certified := row372.extend 6 16321000 28270000 (by decide +kernel)
def row5377 : Certified := row377.extend 6 9142000 21100000 (by decide +kernel)
def row5378 : Certified := row378.extend 6 8809000 21100000 (by decide +kernel)
def row5379 : Certified := row379.extend 6 8405000 21100000 (by decide +kernel)
def row5380 : Certified := row380.extend 6 7948000 21100000 (by decide +kernel)
def row5396 : Certified := row396.extend 6 39580000 57080000 (by decide +kernel)
def row5407 : Certified := row407.extend 6 30950000 43950000 (by decide +kernel)
def row5408 : Certified := row408.extend 6 30927000 43950000 (by decide +kernel)
def row5413 : Certified := row413.extend 6 23450000 33450000 (by decide +kernel)
def row5468 : Certified := row468.extend 6 39580000 57080000 (by decide +kernel)
def row5480 : Certified := row480.extend 6 30927000 43950000 (by decide +kernel)
def row5486 : Certified := row486.extend 6 23430000 33450000 (by decide +kernel)
def row5487 : Certified := row487.extend 6 23371000 33450000 (by decide +kernel)
def row5588 : Certified := row588.extend 6 39580000 57080000 (by decide +kernel)
def row5594 : Certified := row594.extend 6 39575000 57080000 (by decide +kernel)
def row5597 : Certified := row597.extend 6 39510000 57080000 (by decide +kernel)
def row5598 : Certified := row598.extend 6 39476000 57080000 (by decide +kernel)
def row5599 : Certified := row599.extend 6 30950000 43950000 (by decide +kernel)
def row5600 : Certified := row600.extend 6 30927000 43950000 (by decide +kernel)
def row5602 : Certified := row602.extend 6 30752000 43950000 (by decide +kernel)
def row5603 : Certified := row603.extend 6 30611000 43950000 (by decide +kernel)
def row5605 : Certified := row605.extend 6 23450000 33450000 (by decide +kernel)
def row5606 : Certified := row606.extend 6 23430000 33450000 (by decide +kernel)
def row5607 : Certified := row607.extend 6 23371000 33450000 (by decide +kernel)
def row5608 : Certified := row608.extend 6 23276000 33450000 (by decide +kernel)
def row5609 : Certified := row609.extend 6 23149000 33450000 (by decide +kernel)
def row5610 : Certified := row610.extend 6 22995000 33450000 (by decide +kernel)

end Borcea.Affine.Table
