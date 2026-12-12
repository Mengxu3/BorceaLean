import Borcea.PreciseCode

/-! Kernel evaluation of the signed quadrature correction. The equations
below reduce to the original correction for arbitrary weights and nodes. -/
namespace Borcea.Seven.Fast
open Central

def fact (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i t => Nat.mul (Nat.succ i) t) n

def choose (m k : Nat) : Nat :=
  Nat.div (fact m) (Nat.mul (fact k) (fact (Nat.sub m k)))

private def foldSamples (f : Sample → Bal → Bal) : List Sample → Bal
  | [] => ⟨0,0⟩
  | t :: ts => f t (foldSamples f ts)

private noncomputable def recurse (f : Sample → Bal → Bal) (ts : List Sample) : Bal :=
  List.rec (motive := fun _ => Bal) ⟨0,0⟩ (fun t _ z => f t z) ts

@[csimp] private theorem recurse_eq : recurse = foldSamples := by
  funext f ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [foldSamples,← ih]
    rfl

/- Store each moment in one field, least significant first.  The bound
is checked on the sum of both signs, before evaluating the packed sums. -/
private def width := 1536
private def base := Nat.shiftLeft 1 width

private def cap (ts : List Sample) (n : Nat) : Nat :=
  (recurse (fun t z => ⟨Nat.add (Nat.mul (Nat.add t.w.p t.w.n)
    (Nat.pow (Nat.succ t.x.X) n)) z.p,0⟩) ts).p

private def geom (x n : Nat) : Nat :=
  bif Nat.beq x 0 then (bif Nat.beq n 0 then 0 else 1) else
  Nat.div (Nat.sub (Nat.shiftLeft (Nat.pow x n) (Nat.mul width n)) 1)
    (Nat.sub (Nat.shiftLeft x width) 1)

private def table (ts : List Sample) (n : Nat) : Bal :=
  recurse (fun t z =>
    let g := geom t.x.X n
    ⟨Nat.add (Nat.mul t.w.p g) z.p,Nat.add (Nat.mul t.w.n g) z.n⟩) ts

private def digit (k x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mul width k)) base

private def read (z : Bal) (k : Nat) : Bal := ⟨digit k z.p,digit k z.n⟩

private theorem base_eq : base = 2^width := by
  change 1 <<< width = _
  rw [Nat.shiftLeft_eq,Nat.one_mul]

private theorem base_pos : 1 < base := by decide

private theorem geom_eq {x : Nat} (hx : 0 < x) (n : Nat) :
    geom x n = ((x*base)^n-1)/(x*base-1) := by
  have h : Nat.beq x 0 = false := by cases x with | zero => omega | succ k => rfl
  rw [geom,h,cond_false]
  change ((x^n <<< (width*n))-1)/((x <<< width)-1) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.pow_mul,base_eq,Nat.mul_pow]

private theorem geom_zero (x : Nat) : geom x 0 = 0 := by
  cases x with
  | zero => rfl
  | succ x => rw [geom_eq (Nat.succ_pos _),Nat.pow_zero,Nat.sub_self,Nat.zero_div]

private theorem geom_next (x n : Nat) :
    geom x (n+1) = geom x n + x^n*base^n := by
  rcases Nat.eq_zero_or_pos x with h|h
  · subst x
    cases n with
    | zero => simp only [geom_zero,Nat.pow_zero,Nat.one_mul,Nat.zero_add]; rfl
    | succ n => rw [Nat.zero_pow (Nat.succ_pos _),Nat.zero_mul,Nat.add_zero]; rfl
  rw [geom_eq h,geom_eq h,← Nat.mul_pow]
  have hy : 1 < x*base := Nat.lt_of_lt_of_le base_pos (Nat.le_mul_of_pos_left _ h)
  generalize x*base = y at hy ⊢
  have he : y^(n+1)-1 = y^n-1+y^n*(y-1) := by
    have hp : 0 < y^n := Nat.pow_pos (by omega)
    have hq : y^n ≤ y^n * y := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.pow_succ,Nat.mul_sub,Nat.mul_one]
    omega
  rw [he,Nat.add_mul_div_right _ _ (by omega)]

private def part (b : Bool) (z : Bal) := bif b then z.p else z.n

private theorem table_cons (b : Bool) (t : Sample) (ts : List Sample) (n : Nat) :
    part b (table (t::ts) n) = part b t.w * geom t.x.X n + part b (table ts n) := by
  cases b <;> rfl

private theorem moments_cons (b : Bool) (t : Sample) (ts : List Sample) (n : Nat) :
    part b (moments n (t::ts)) = part b t.w * t.x.X^n + part b (moments n ts) := by
  cases b <;> rfl

private theorem table_zero (b : Bool) (ts : List Sample) : part b (table ts 0) = 0 := by
  induction ts with
  | nil => cases b <;> rfl
  | cons t ts ih => rw [table_cons,geom_zero,Nat.mul_zero,ih]

private theorem table_next (b : Bool) (ts : List Sample) (n : Nat) :
    part b (table ts (n+1)) = part b (table ts n) + base^n * part b (moments n ts) := by
  induction ts with
  | nil => cases b <;> simp [part,table,recurse,moments,Nat.mul_zero]
  | cons t ts ih =>
    rw [table_cons,geom_next,ih,table_cons,moments_cons,Nat.mul_add,Nat.mul_add]
    ac_rfl

private theorem moments_le (b : Bool) (ts : List Sample) {k n : Nat} (hk : k ≤ n) :
    part b (moments k ts) ≤ cap ts n := by
  induction ts with
  | nil => cases b <;> exact Nat.le_refl _
  | cons t ts ih =>
    rw [moments_cons]
    change _ ≤ (t.w.p+t.w.n)*(t.x.X+1)^n + cap ts n
    have hh : part b t.w ≤ t.w.p+t.w.n := by cases b <;> simp [part]
    exact Nat.add_le_add (Nat.mul_le_mul hh
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_right (Nat.succ_pos _) hk))) ih

private theorem table_lt (b : Bool) (ts : List Sample) {n : Nat} (h : cap ts n < base)
    (i : Nat) (hi : i ≤ n) : part b (table ts i) < base^i := by
  induction i with
  | zero => rw [table_zero,Nat.pow_zero]; decide
  | succ i ih =>
    have h' := Nat.le_of_succ_le hi
    have hm := Nat.lt_of_le_of_lt (moments_le b ts h') h
    rw [table_next,Nat.pow_succ]
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ hm)
    rw [Nat.mul_succ,Nat.add_comm]
    exact Nat.add_lt_add_left (ih h') _

private theorem digit_eq (b : Bool) (ts : List Sample) {n : Nat} (h : cap ts n < base)
    {j k : Nat} (hj : j ≤ n) (hk : k < j) :
    digit k (part b (table ts j)) = part b (moments k ts) := by
  have he (x : Nat) : digit k x = x / base^k % base := by
    change (x >>> (width*k)) % base = _
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,base_eq]
  have hp : 0 < base^k := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one base_pos)
  induction j with
  | zero => omega
  | succ j ih =>
    rw [he,table_next]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with heq|hlt
    · subst j
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (table_lt b ts h k (by omega)),
        Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (moments_le b ts (show k ≤ n by omega)) h)]
    · have hj' : j = k + (j-k-1+1) := by omega
      rw [show base^j = base^k * (base*base^(j-k-1)) by
        rw [Nat.mul_comm base (base^(j-k-1)),← Nat.pow_succ,← Nat.pow_add,← hj'],
        Nat.mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.mul_assoc, Nat.add_mul_mod_self_left,
        ← he]
      exact ih (by omega) hlt

private theorem read_eq (ts : List Sample) {n : Nat} (h : cap ts n < base) {k : Nat} (hk : k < n) :
    read (table ts n) k = moments k ts := by
  have hp := digit_eq true ts h (Nat.le_refl n) hk
  have hn := digit_eq false ts h (Nat.le_refl n) hk
  simp only [part,cond_true,cond_false] at hp hn
  rw [read,hp,hn]

def charge (d : Region) (s k : Nat) (u : Bal) : Bal :=
  let m := Nat.succ k
  let p := Nat.add (Nat.mul Precise.stretch (Nat.pow s m)) (Nat.mul u.n m)
  let n := Nat.mul u.p m
  let a := Nat.sub p n
  let b := Nat.sub n p
  let D := Nat.mul m (Nat.pow S m)
  bif Nat.ble k 2 then
    ⟨Nat.div (Nat.add (Nat.mul a (d.lo k)) (Nat.mul b 10000000000000)) D,
      Nat.succ (Nat.div (Nat.add (Nat.mul b (d.hi k)) (Nat.mul a 10000000000000)) D)⟩
  else
    let h := Nat.mul (choose d.M k) S
    ⟨Nat.div (Nat.mul b h) D,
      Nat.succ (Nat.div (Nat.add (Nat.mul b (Nat.mul 2 h)) (Nat.mul a h)) D)⟩

private def cost (d : Region) (s : Nat) (lookup : Bal) (n : Nat) : Bal :=
  Nat.rec (motive := fun _ => Bal) ⟨0,0⟩ (fun k z =>
    let t := charge d s k (read lookup k)
    ⟨Nat.add z.p t.p,Nat.add z.n t.n⟩) n

private theorem fact_eq (n : Nat) : fact n = factorial n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [factorial,← ih]
    rfl

private theorem choose_eq (m k : Nat) : choose m k = binom m k := by
  simp only [choose,binom,fact_eq]
  rfl

theorem charge_eq (d : Region) (s k : Nat) (ts : List Sample) :
    charge d s k (moments k ts) = Precise.coefPay d s k ts := by
  simp only [charge,Precise.coefPay,Precise.resid,choose_eq]
  by_cases h : k ≤ 2
  · rw [Nat.ble_eq_true_of_le h,cond_true,if_pos h]
    rfl
  · have he : Nat.ble k 2 = false := by simp [← Bool.not_eq_true,h]
    rw [he,cond_false,if_neg h]
    simp only [Bal.pay,Nat.mul_zero,Nat.zero_add]
    rfl


private theorem cost_eq (d : Region) (s : Nat) (ts : List Sample) {n : Nat}
    (h : cap ts n < base) (j : Nat) (hj : j ≤ n) :
    cost d s (table ts n) j = Precise.charges d s ts j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Precise.charges,← ih (Nat.le_of_succ_le hj),← charge_eq,← read_eq ts h hj]
    rfl

def charges (d : Region) (s : Nat) (ts : List Sample) (n : Nat) : Bal :=
  bif Nat.blt (cap ts n) base then cost d s (table ts n) n
  else Precise.charges d s ts n

theorem charges_eq (d : Region) (s : Nat) (ts : List Sample) (n : Nat) :
    charges d s ts n = Precise.charges d s ts n := by
  unfold charges
  cases h : Nat.blt (cap ts n) base with
  | false => rfl
  | true => exact cost_eq d s ts (Nat.blt_eq.mp h) n (Nat.le_refl n)

end Borcea.Seven.Fast
