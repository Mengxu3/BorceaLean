import Borcea.FarPolyEq

/-! Signed arithmetic for the four integer evaluations. The first
component minus the second is the evaluation, while their sum bounds
the polynomial with absolute values on the coefficients. -/
namespace Borcea.Far.Check
abbrev ZZ := ℕ × ℕ
def zz (x : ℤ) : ZZ := (x.toNat, (-x).toNat)
def ap (x y : ZZ) : ZZ := (x.1+y.1,x.2+y.2)
def tm (x y : ZZ) : ZZ := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def ev (x : ZZ) : ℤ := (x.1:ℤ)-x.2
def total (x : ZZ) : ℕ := x.1+x.2

def key (p : Poly) : ZZ :=
  (wt (wt (wt Int.toNat B) Y) A p,wt (wt (wt (fun x : ℤ => (-x).toNat) B) Y) A p)

private theorem read_sub {α : Type} {f : α → ℤ} {g h : α → ℕ}
    (he : ∀ i, f i = (g i:ℤ)-h i) (a : ℕ) (p : List α) :
    readZ f a p = (wt g a p:ℤ) - wt h a p := by
  induction p with
  | nil => simp [readZ,wt]
  | cons i p ih =>
    rw [readZ,wt,wt,ih,he]
    push_cast
    ring

theorem key_eq (p : Poly) : hash A Y B p = ev (key p) := by
  have he (i : ℤ) : id i = (i.toNat:ℤ)-(-i).toNat := by simp
  exact read_sub (read_sub (read_sub he B) Y) A p

structure Rep (a y t : ℕ) (p : Poly) (v : ZZ) : Prop where
  read : hash a y t p = ev v
  bound : cost a y t p ≤ total v

variable {a y t : ℕ} {p q : Poly} {u v : ZZ}

theorem repLit (i : ℤ) : Rep a y t (lit i) (zz i) := by
  have hl := polyLaw a y t
  constructor
  · rw [hl.val_read,ev,zz]; dsimp; omega
  · rw [hl.val_w,total,zz]; dsimp; omega

theorem Rep.add (hp : Rep a y t p u) (hq : Rep a y t q v) :
    Rep a y t (Check.add p q) (ap u v) := by
  have hl := polyLaw a y t
  constructor
  · exact (hl.add_read p q).trans (by rw [hp.read,hq.read]; unfold ap ev; dsimp; omega)
  · refine (hl.add_w p q).trans ((Nat.add_le_add hp.bound hq.bound).trans_eq ?_)
    simp only [total,ap]
    omega

theorem Rep.mul (hp : Rep a y t p u) (hq : Rep a y t q v) :
    Rep a y t (Check.mul p q) (tm u v) := by
  have hl := polyLaw a y t
  constructor
  · refine (hl.mul_read p q).trans ?_
    rw [hp.read,hq.read]; simp only [ev,tm]; push_cast; ring
  · refine (hl.mul_w p q).trans ((Nat.mul_le_mul hp.bound hq.bound).trans_eq ?_)
    simp only [total,tm]; ring

theorem repA : Rep a y t realPart (a,0) := by
  constructor <;> simp [hash,cost,realPart,readZ,wt,ev,total]
theorem repY : Rep a y t excess (y,0) := by
  constructor <;> simp [hash,cost,excess,readZ,wt,ev,total]
theorem repT : Rep a y t imagSq (t,0) := by
  constructor <;> simp [hash,cost,imagSq,readZ,wt,ev,total]

abbrev ZP := ZZ × ZZ
def cp (p q : ZP) : ZP := (ap p.1 q.1, ap p.2 q.2)
def st (a t : ℕ) (s : ℤ) (c : ZZ) (p : ZP) : ZP :=
  let r := ap (a,0) (zz s)
  (tm c (ap (tm r p.1) (tm (zz (-1)) (tm (t,0) p.2))),tm c (ap p.1 (tm r p.2)))
def zs (t : ℕ) (p : ZP) : ZZ := ap (tm p.1 p.1) (tm (t,0) (tm p.2 p.2))
def zd (y k j : ℕ) : ZZ := tm (zz (den k)) (ap (zz (82-(k:ℤ)+j)) (y,0))
def zn (y k j : ℕ) : ZZ := tm (zz (num k * ((k:ℤ)-j))) (ap (zz 80) (y,0))

def rr (a y t k : ℕ) : ℕ → ZP × ZP × ZP
  | 0 => let u : ZP := (zz 1,(0,0)); (u,u,u)
  | j+1 =>
    let p := rr a y t k j
    let o := st a t (-1) (zn y k j) p.2.2
    (cp (st a t 1 (zd y k j) p.1) o,st a t 1 (zd y k j) p.2.1,o)

def delta (a y t k : ℕ) : ZZ :=
  let p := rr a y t k k
  ap (tm (zz 10000) (zs t p.1)) (tm (zz (-729)) (zs t p.2.1))

def Both (a y t : ℕ) (p : Pair) (u : ZP) : Prop :=
  Rep a y t p.1 u.1 ∧ Rep a y t p.2 u.2
variable {g g' : Pair} {w w' : ZP}

theorem Both.step (s : ℤ) (h : Rep a y t p u) (hg : Both a y t g w) :
    Both a y t (Check.step s p g) (st a t s u w) := by
  have hr : Rep a y t (add realPart (lit s)) (ap (a,0) (zz s)) := repA.add (repLit _)
  exact ⟨h.mul ((hr.mul hg.1).add ((repLit (-1)).mul (repT.mul hg.2))),
    h.mul (hg.1.add (hr.mul hg.2))⟩

theorem Both.add (hg : Both a y t g w) (hg' : Both a y t g' w') :
    Both a y t (pairAdd g g') (cp w w') :=
  ⟨hg.1.add hg'.1,hg.2.add hg'.2⟩
theorem Both.sq (hg : Both a y t g w) :
    Rep a y t (Check.sq g) (zs t w) :=
  (hg.1.mul hg.1).add (repT.mul (hg.2.mul hg.2))

theorem rr_ok (a y t k j : ℕ) :
    Both a y t (run k j).1 (rr a y t k j).1 ∧
    Both a y t (run k j).2.1 (rr a y t k j).2.1 ∧
    Both a y t (run k j).2.2 (rr a y t k j).2.2 := by
  induction j with
  | zero =>
    have he : Both a y t (lit 1,[]) (zz 1,(0,0)) := ⟨repLit 1,by constructor <;> simp [hash,cost,ev,total,wt,readZ]⟩
    exact ⟨he,he,he⟩
  | succ j ih =>
    have hd : Rep a y t (D k j) (zd y k j) := (repLit _).mul ((repLit _).add repY)
    have hn : Rep a y t (N k j) (zn y k j) := (repLit _).mul ((repLit _).add repY)
    have ho := ih.2.2.step (-1) hn
    exact ⟨(ih.1.step 1 hd).add ho,ih.2.1.step 1 hd,ho⟩

theorem delta_ok (a y t k : ℕ) : Rep a y t (diff k) (delta a y t k) :=
  ((repLit _).mul (rr_ok a y t k k).1.sq).add ((repLit _).mul (rr_ok a y t k k).2.1.sq)

def eqTest (u v : ZZ) : Prop := u.1+v.2 = v.1+u.2
instance (u v : ZZ) : Decidable (eqTest u v) := inferInstanceAs (Decidable (u.1+v.2 = v.1+u.2))

theorem certified {k : ℕ} {p : Poly} (he : eqTest (delta A Y B k) (key p))
    (ha : total (delta 1 Y B k) + cost 1 Y B p < A)
    (hy : total (delta 1 1 B k) + cost 1 1 B p < Y)
    (hb : total (delta 1 1 1 k) + cost 1 1 1 p < B)
    (hs : (p.all fun q => q.all (check 6)) = true)
    (a y b : ℝ) (ha' : 0 ≤ a) (hy' : 0 ≤ y) :
    27/100 * ‖ce a y b (run k k).2.1‖ ≤ ‖ce a y b (run k k).1‖ := by
  have hh : hash A Y B (diff k) = hash A Y B p := by
    rw [(delta_ok _ _ _ _).read,key_eq]
    unfold eqTest at he
    unfold ev
    omega
  have hd := recover hh
    ((Nat.add_le_add_right (delta_ok _ _ _ _).bound _).trans_lt ha)
    ((Nat.add_le_add_right (delta_ok _ _ _ _).bound _).trans_lt hy)
    ((Nat.add_le_add_right (delta_ok _ _ _ _).bound _).trans_lt hb) a y b
  have hp : 0 ≤ pe a y b p := by
    simp only [List.all_eq_true] at hs
    exact val_nonneg ha' fun i hi => val_nonneg hy' fun j hj =>
      check_sound (hs i hi j hj) (sq_nonneg _)
  rw [← hd] at hp
  simp only [diff,pe_add,pe_mul,pe_lit,ce_sq] at hp
  norm_num at hp
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hp]

end Borcea.Far.Check
