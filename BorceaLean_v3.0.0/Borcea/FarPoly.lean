import Borcea.MomentBounds

/-!
# Integer polynomials in nested Horner form

The internal lists start with the constant term. To certify a univariate
polynomial on the nonnegative half-line, split at 1 and respectively
substitute 1+x and 1/(1+x). Denominator clearing on the latter half
amounts to reversing the list.
-/
namespace Borcea.Far.Check

class Ops (α : Type) where
  lit : ℤ → α
  plus : α → α → α
  times : α → α → α
  zero : α

export Ops (lit plus times zero)
instance : Ops ℤ := ⟨id, (·+·), (·*·), 0⟩

variable {α : Type} [Ops α]

def add : List α → List α → List α
  | [], y => y
  | x::xs, [] => x::xs
  | x::xs, y::ys => plus x y :: add xs ys

def mul : List α → List α → List α
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => times x y :: add (ys.map (times x)) (mul xs (y::ys))

instance : Ops (List α) := ⟨fun i => [lit i], add, mul, []⟩

def shift : List ℤ → List ℤ
  | [] => []
  | x :: xs => add [x] (mul [1,1] (shift xs))

def check : ℕ → List ℤ → Bool
  | 0, p => p.all (fun i => decide (0 ≤ i))
  | d+1,p => p.all (fun i => decide (0 ≤ i)) ||
    (decide (0 ≤ p.headD 0) && check d (shift p) && check d (shift p.reverse))

noncomputable section

def val (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | y::ys => f y + x * val f x ys

structure Sound (f : α → ℝ) : Prop where
  lit_eq : ∀ i, f (lit i) = i
  plus_eq : ∀ i j, f (plus i j) = f i + f j
  times_eq : ∀ i j, f (times i j) = f i * f j
  zero_eq : f zero = 0

theorem castSound : Sound (fun i : ℤ => (i:ℝ)) :=
  ⟨fun _ => rfl, Int.cast_add, Int.cast_mul, Int.cast_zero⟩

variable {f : α → ℝ}

theorem val_add (hf : Sound f) (a : ℝ) (x y : List α) :
    val f a (add x y) = val f a x + val f a y := by
  induction x generalizing y with
  | nil => simp [add,val]
  | cons x xs ih =>
    cases y with
    | nil => simp [add,val]
    | cons y ys => rw [add,val,hf.plus_eq,ih,val,val]; ring

theorem val_times (hf : Sound f) (a : ℝ) (x : α) (y : List α) :
    val f a (y.map (times x)) = f x * val f a y := by
  induction y with
  | nil => simp [val]
  | cons y ys ih => rw [List.map_cons,val,hf.times_eq,ih,val]; ring

theorem val_mul (hf : Sound f) (a : ℝ) (x y : List α) :
    val f a (mul x y) = val f a x * val f a y := by
  induction x generalizing y with
  | nil => simp [mul,val]
  | cons x xs ih =>
    cases y with
    | nil => simp [mul,val]
    | cons y ys =>
      rw [mul,val,hf.times_eq,val_add hf,val_times hf,ih,val,val]
      ring

theorem Sound.val_sound (hf : Sound f) (a : ℝ) : Sound (val f a) := by
  refine ⟨?_, val_add hf a, val_mul hf a, rfl⟩
  intro i
  change val f a [lit i] = _
  simp [val,hf.lit_eq]

omit [Ops α] in
theorem val_nonneg {a : ℝ} (ha : 0 ≤ a) {p : List α} (hp : ∀ i ∈ p, 0 ≤ f i) :
    0 ≤ val f a p := by
  induction p with
  | nil => exact le_rfl
  | cons i p ih =>
    exact add_nonneg (hp i (by simp)) (mul_nonneg ha (ih fun j h => hp j (by simp [h])))

abbrev eval := val (fun i : ℤ => (i:ℝ))

theorem val_shift (p : List ℤ) (a : ℝ) : eval a (shift p) = eval (1+a) p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    unfold eval at *
    rw [shift,val_add castSound,val_mul castSound,ih]
    simp [val]

theorem val_append (p : List ℤ) (i : ℤ) (a : ℝ) :
    eval a (p ++ [i]) = eval a p + a^p.length*i := by
  induction p with
  | nil => simp [eval,val]
  | cons x p ih =>
    unfold eval at *
    rw [List.cons_append,val,ih,List.length_cons,val,pow_succ]
    ring

theorem rev (p : List ℤ) {a : ℝ} (ha : 0 < a) :
    a^p.length * eval a⁻¹ p.reverse = a * eval a p := by
  induction p with
  | nil => simp [eval,val]
  | cons x p ih =>
    have hv : eval a (x::p) = x+a*eval a p := rfl
    rw [List.reverse_cons, val_append, List.length_reverse, List.length_cons, pow_succ,
      hv, mul_add, mul_right_comm, ih, inv_pow]
    have hn := pow_ne_zero p.length ha.ne'
    field_simp
    ring

theorem check_sound {d : ℕ} {p : List ℤ} {a : ℝ}
    (hc : check d p = true) (ha : 0 ≤ a) : 0 ≤ eval a p := by
  have he {p : List ℤ} {a : ℝ} (ha : 0 ≤ a) (h : p.all (fun i => decide (0 ≤ i)) = true) : 0 ≤ eval a p := by
    apply val_nonneg ha
    simp only [List.all_eq_true,decide_eq_true_eq] at h
    exact fun i hi => by exact_mod_cast h i hi
  induction d generalizing a p with
  | zero => exact he ha hc
  | succ d ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with h|⟨⟨h₀,h₁⟩,h₂⟩
    · exact he ha h
    by_cases hh : 1 ≤ a
    · have h := ih h₁ (sub_nonneg.mpr hh)
      rw [val_shift, add_sub_cancel] at h
      exact h
    by_cases h : a = 0
    · subst a
      cases p <;> simp [eval,val] at h₀ ⊢
      exact h₀
    have hp := lt_of_le_of_ne ha (Ne.symm h)
    have ht := ih h₂ (sub_nonneg.mpr (one_le_inv₀ hp |>.mpr (le_of_not_ge hh)))
    rw [val_shift, add_sub_cancel] at ht
    have hu := mul_nonneg (pow_nonneg ha p.length) ht
    rw [rev p hp] at hu
    exact nonneg_of_mul_nonneg_right hu hp

end
end Borcea.Far.Check
