import Borcea.WeightedCode

/-! Kernel evaluation for the weighted logarithmic disks. The integer
bounds are packed in 34-bit entries. The proof compares every table
entry to the original definition, including the coarser grid. -/
namespace Borcea.Seven.Fast
open Central
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def arcLo (j : Nat) := Nat.mod (Nat.shiftRight
    20881384700147808984589146616839780724838214501063003331004827545149204227870708400014341983928470946750994993098391298327434225333705504614005846658263858811908571826635499596345155165788367468743756971625607406596348682227528602313172213204536047733068279598721279587946639686722123057404078937149265327990419733178338270913895313775442094247361700113370357684205609590981982651908843689215376841634677825834058651076541481001640634669957375266384314737753135472849238402648175879517458672529576597039524820112711576821847350901095170379897301731313451695826453056348436905918280263327375980160354046012861605260511473650354385871646546845351631430763452679235455728039521311835217309385870662674660564295991591650862991635988824430283740151841135911264018979018136810439008644545278799264911721990745891993664110059490767886175929476219723425086612602131476244449073187595060299239215462842339717619686760073065283874951218069504
    (Nat.mul 34 j)) 17179869184

def arcHi (j : Nat) := Nat.mod (Nat.shiftRight
    20881384708657974016951918089748815917913134680475901647880699733418204952494735059853770243071712170652164190431496083371931672113904918209512471853498551449279190941180133748583245859374316615054113895961095357086937481958418129313169444090011646327193081463428015678283702546786248015166371431629303304054737584911523573380124964041430440978032302683866574772470450110468167976108014130549449982192677409138664312473993972039355741623359229418448674403737809116649831545880350298601617646583038081174358812062828128686940745766496234563188457526444264395521630841787949539130803349968950224283387652818811242190539446165592010247826213888358821524354030575584744257289706044690294946587906325201051514860184921808480904017405225432394556007224090935057562714952920283628186711167722505541705664996014406186576790574172680745429984473767276855567737339259270802468596749406783073987471390335443103892375726841747637242076229271552
    (Nat.mul 34 j)) 17179869184

def radHi (j : Nat) := Nat.mod (Nat.shiftRight
    11777580538838305353988054243966221639047243945826745534784997032371195551578597476445354074326544613253131985728866573695634537772641459712513271799663689990086788831025291562681113784415617517568523348423120131179154498460836533273492525314378475542194339550643387702102302628018064199210872016455617739443381692971605217909351259046419566900950043633321346578046143033707916146887461084892626886109238821796610729797138761841183457326352618973682430074026263258933459704089348447378393043757850315044505187310197743236214269487371418435995737291363787239453562047901618596662431255949551976288440023080398154053961931488301978084492253241537944911138757684380761096707891007619543843213603982463542996716186034879205890879511876874512576892683258050778096950626344774601152109883132867446200357594902845025899575524870872356057250991001198136360116432155274920759517528341160718947435023986039256065154053458889020660129611120640
    (Nat.mul 34 j)) 17179869184


private theorem tables : ∀ j : Fin 91,
    arcLo j = Weighted.arcLo j ∧ arcHi j = Weighted.arcHi j ∧ radHi j = Weighted.radHi j ∧
    (j.val % 5 = 0 → arcLo j = Seven.arcLo j ∧ arcHi j = Seven.arcHi j ∧ radHi j = Seven.radHi j) := by
  decide +kernel

def mx (x y : Nat) := bif Nat.ble x y then y else x
def mn (x y : Nat) := bif Nat.ble x y then x else y
section
local infixl:65 (priority := high) "+" => Nat.add
local infixl:65 (priority := high) "-" => Nat.sub
local infixl:70 (priority := high) "*" => Nat.mul
local infixl:70 (priority := high) "/" => Nat.div
local infixr:80 (priority := high) "^" => Nat.pow

def expPoly (D X : Nat) : Nat :=
  X^7+21*D^2*X^5+70*D^3*X^4+315*D^4*X^3+924*D^5*X^2+1855*D^6*X+1854*D^7

def expUp (p n : Nat) : Nat :=
  let D := 320000000000
  let X := D+n-p
  10000000000*(5040*D^7)^32 / (expPoly D X)^32 + 1

def trigDen : Nat := 6402373705728000*S^17

def cPos (x : Nat) :=
  S*trigDen +
  6402373705728000*x^0*S^18 +
  266765571072000*x^4*S^14 +
  158789030400*x^8*S^10 +
  13366080*x^12*S^6 +
  306*x^16*S^2

def cNeg (x : Nat) :=
  3201186852864000*x^2*S^16 +
  8892185702400*x^6*S^12 +
  1764322560*x^10*S^8 +
  73440*x^14*S^4 +
  1*x^18*S^0

def cLo (x : Nat) :=
  if x ≤ 31400000000 then (cPos x-cNeg x)/trigDen - 500 else 0

def estimate (d : Region) (M lo hi lower upper rad : Nat) :=
  let q := mx (d.β-d.M*d.i*lo/S) (d.M*d.j*hi/S+1-d.β) + d.M*rad
  let c := cLo q
  bif Nat.ble S c then
    let cost := d.M*d.r*hi/S+1+d.M*rad - d.M*lower
    let L := bif Nat.ble cost 320000000000 then S*S/expUp cost 0 else 0
    S+(c-S)*L/S
  else
    let p := d.M*(upper+rad)
    let U := bif Nat.ble p 320000000000 then mn M (expUp p (d.M*d.l*lo/S)) else M
    (S*S-(S-c)*U)/S

def second (d : Region) (j M : Nat) :=
  let x := j*100000000
  let w := S*radHi j/(d.a-x)+1
  estimate d M (arcLo j + x*x/(2*d.b)) (arcHi j + w)
    (S*(arcLo j-x)/d.b) (S*(arcHi j-x)/(d.a-x)+1) w

def loNode (d : Region) (j M : Nat) :=
  bif Nat.ble j 90 then
    let first := estimate d M (arcLo j) (arcHi j) 0 0 (radHi j)
    bif Nat.blt S d.a then mx first (second d j M) else first
  else S-M

def plane0 (d : Region) (q : Plane) :=
  let offset := mx (d.b-q.A*100000000) (q.A*100000000-d.a)
  let credit := ((-q.c).toNat*S+(-q.u).toNat*d.l)*100
  let debit := (q.c.toNat*S+q.u.toNat*d.r+q.v*offset)*100
  (credit-debit)/S

def nodeM (d : Region) : Node → Nat
  | .unit _ => S
  | .plane p => mn S (expUp 0 (d.M*plane0 d p.p))

def fastPay (w : Bal) (L M S : Nat) : Bal :=
  let a := w.p-w.n
  let b := w.n-w.p
  bif Nat.beq b 0 then ⟨a*L/S, Nat.succ a⟩ else ⟨b,Nat.succ (b*(M+S)/S)⟩

def pay (d : Region) (t : Sample) : Bal :=
  let M := nodeM d t.x
  fastPay t.w (loNode d t.x.j M) M S

def samples (d : Region) : List Sample → Bal
  | [] => ⟨0,0⟩
  | t :: ts =>
    let x := pay d t
    let y := samples d ts
    ⟨x.p+y.p, x.n+y.n⟩
end

private theorem mx_eq (x y : Nat) : mx x y = max x y := by
  simp only [mx, cond_eq_if, Nat.ble_eq]
  split
  · exact (Nat.max_eq_right ‹x ≤ y›).symm
  · exact (Nat.max_eq_left (by omega : y ≤ x)).symm

private theorem mn_eq (x y : Nat) : mn x y = min x y := by
  simp only [mn, cond_eq_if, Nat.ble_eq]
  split
  · exact (Nat.min_eq_left ‹x ≤ y›).symm
  · exact (Nat.min_eq_right (by omega : y ≤ x)).symm

private theorem estimate_eq (d : Region) (M lo hi lower upper rad : Nat) :
    estimate d M lo hi lower upper rad =
    (⟨lo,hi,lower,upper,rad⟩ : Weighted.Band).estimate d M := by
  simp only [estimate, mx_eq, mn_eq, cond_eq_if, Nat.ble_eq]
  rfl

private theorem second_eq (d : Region) (j M : Nat) (hj : j ≤ 90) :
    second d j M = (Weighted.second d j).estimate d M := by
  obtain ⟨hl,hh,hr,_⟩ := tables ⟨j,Nat.lt_succ_of_le hj⟩
  unfold second
  simp only [hl,hh,hr,estimate_eq]
  rfl

private theorem direct_eq (d : Region) (j M : Nat) (hj : j ≤ 90) :
    estimate d M (arcLo j) (arcHi j) 0 0 (radHi j) =
      (Weighted.direct j).estimate d M := by
  obtain ⟨hl,hh,hr,_⟩ := tables ⟨j,Nat.lt_succ_of_le hj⟩
  rw [hl,hh,hr,estimate_eq]
  rfl

private theorem coarse_eq (d : Region) (j M : Nat) (hj : j ≤ 90) (h : j%5 = 0) :
    estimate d M (arcLo j) (arcHi j) 0 0 (radHi j) = d.loNode j M := by
  obtain ⟨hl,hh,hr⟩ := (tables ⟨j,Nat.lt_succ_of_le hj⟩).2.2.2 h
  rw [hl,hh,hr,estimate_eq,Region.loNode,if_pos ⟨hj,h⟩]
  simp only [Weighted.Band.estimate,Weighted.Band.modulusLo,Weighted.Band.expCost,
    Weighted.Band.modulusHi, Nat.mul_zero,Nat.sub_zero,Nat.zero_add]
  rfl

/-- The direct lower bound always dominates the fallback S−M. -/
private theorem lower (b : Weighted.Band) (d : Region) (M : Nat) :
    S-M ≤ b.estimate d M := by
  have hU : b.modulusHi d M ≤ M := by
    unfold Weighted.Band.modulusHi
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  unfold Weighted.Band.estimate Region.signedLower
  split
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < S)).mpr
    rw [Nat.sub_mul]
    apply Nat.sub_le_sub_left
    rw [Nat.mul_comm M S]
    exact Nat.mul_le_mul (Nat.sub_le _ _) hU

private theorem include_best (d : Region) (l x y : Nat) (h : l ≤ x) :
    (if S < d.a then max x y else x) =
      max l (if S < d.a then max x y else x) := by
  apply (Nat.max_eq_right ?_).symm
  split
  · exact Nat.le_trans h (Nat.le_max_left _ _)
  · exact h

theorem loNode_eq (d : Region) (j M : Nat) :
    loNode d j M = Weighted.loNode d j M := by
  by_cases hj : j ≤ 90
  · simp only [loNode, Weighted.loNode, mx_eq, cond_eq_if, Nat.ble_eq, Nat.blt_eq,
      if_pos hj, second_eq d j M hj]
    by_cases h : j % 5 = 0
    · rw [if_pos h, coarse_eq d j M hj h]
      exact include_best _ _ _ _ (Nat.le_refl _)
    · rw [if_neg h, direct_eq d j M hj]
      apply include_best
      rw [Region.loNode,if_neg (show ¬ (j ≤ 90 ∧ j%5 = 0) from fun H => h H.2)]
      exact lower _ _ _
  · simp [loNode,Weighted.loNode,hj,Region.loNode,cond_eq_if]

private theorem pmul (x y : Nat) : Nat.mul x y = x*y := rfl
private theorem padd (x y : Nat) : Nat.add x y = x+y := rfl
private theorem psub (x y : Nat) : Nat.sub x y = x-y := rfl
private theorem pdiv (x y : Nat) : Nat.div x y = x/y := rfl

private theorem plane0_eq (d : Region) (p : Support) :
    plane0 d p.p = d.toBox.planeBound p 0 := by
  simp only [plane0,mx_eq,pmul,padd,psub,pdiv,Box.planeBound,Box.credit,Box.debit,
    Box.offset,if_true]

theorem expUp_eq (p n : Nat) : expUp p n = Central.expUp p n := rfl

theorem nodeM_eq (d : Region) (x : Node) : nodeM d x = x.M d := by
  cases x with
  | unit => rfl
  | plane p =>
    simp only [nodeM,Node.M,mn_eq,expUp_eq,pmul,plane0_eq]

private theorem fastPay_eq (w : Bal) (L M S : Nat) (hS : 0 < S) :
    fastPay w L M S = w.pay S L (M+S) S := by
  simp only [fastPay, Bal.pay, pmul,padd,psub,pdiv,cond_eq_if,Nat.beq_eq]
  split
  · rename_i h
    simp only [h,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.mul_div_cancel _ hS]
  · rename_i h
    have ha : w.p-w.n = 0 := by omega
    simp only [ha,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.mul_div_cancel _ hS]

private theorem pay_eq (d : Region) (t : Sample) : pay d t = Weighted.pay d t := by
  simp only [pay,Weighted.pay,loNode_eq,nodeM_eq]
  exact fastPay_eq _ _ _ _ (by decide)

theorem samples_eq (d : Region) (ts : List Sample) : samples d ts = Weighted.samples d ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [samples,Weighted.samples,ih,pay_eq]
    rfl

end Borcea.Seven.Fast
