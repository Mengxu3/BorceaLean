import Borcea.FarPolyData

/-!
# Deterministic exact check of multivariate coefficients

We compare at three nested integer bases. At each base the sum of
the absolute values of all coefficients of the difference is strictly
smaller than that base. No nonzero difference with such coefficients
can evaluate to zero. The substitutions are exact integers.
-/
namespace Borcea.Far.Check
variable {α : Type}

def wt (f : α → ℕ) (x : ℕ) : List α → ℕ
  | [] => 0
  | y::ys => f y + x * wt f x ys

def readZ (f : α → ℤ) (x : ℕ) : List α → ℤ
  | [] => 0
  | y::ys => f y + x * readZ f x ys

structure Law [Ops α] (f : α → ℤ) (w : α → ℕ) : Prop where
  zero_read : f zero = 0
  add_read : ∀ i j, f (plus i j) = f i + f j
  mul_read : ∀ i j, f (times i j) = f i * f j
  val_read : ∀ i, f (lit i) = i
  zero_w : w zero = 0
  add_w : ∀ i j, w (plus i j) ≤ w i + w j
  mul_w : ∀ i j, w (times i j) ≤ w i * w j
  val_w : ∀ i, w (lit i) = i.natAbs
  ge : ∀ i, (f i).natAbs ≤ w i

theorem intLaw : Law (α := ℤ) id Int.natAbs :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, Int.natAbs_add_le,
    fun i j => (Int.natAbs_mul i j).le, fun _ => rfl, fun _ => le_rfl⟩

section
variable [Ops α] {f : α → ℤ} {w : α → ℕ} (h : Law f w) (a : ℕ)
include h

theorem Law.add (x y : List α) :
    readZ f a (Check.add x y) = readZ f a x + readZ f a y ∧
    wt w a (Check.add x y) ≤ wt w a x + wt w a y := by
  induction x generalizing y with
  | nil => simp [Check.add, readZ, wt]
  | cons x xs ih =>
    cases y with
    | nil => simp [Check.add, readZ, wt]
    | cons y ys =>
      simp only [Check.add, readZ, wt, h.add_read, (ih ys).1]
      constructor
      · ring
      · linarith only [h.add_w x y,Nat.mul_le_mul_left a (ih ys).2]

theorem Law.scale (x : α) (y : List α) :
    readZ f a (y.map (times x)) = f x * readZ f a y ∧
    wt w a (y.map (times x)) ≤ w x * wt w a y := by
  induction y with
  | nil => simp [readZ,wt]
  | cons y ys ih =>
    simp only [List.map_cons, readZ, wt, h.mul_read, ih.1]
    constructor
    · ring
    · linarith only [h.mul_w x y,Nat.mul_le_mul_left a ih.2]

theorem Law.mul (x y : List α) :
    readZ f a (Check.mul x y) = readZ f a x * readZ f a y ∧
    wt w a (Check.mul x y) ≤ wt w a x * wt w a y := by
  induction x generalizing y with
  | nil => simp [Check.mul, readZ, wt]
  | cons x xs ih =>
    cases y with
    | nil => simp [Check.mul, readZ, wt]
    | cons y ys =>
      have hs := h.add a (ys.map (times x)) (Check.mul xs (y::ys))
      have hi := ih (y::ys)
      simp only [readZ,wt] at hi
      simp only [Check.mul, readZ, wt, h.mul_read, hs.1, (h.scale a x ys).1,hi.1]
      constructor
      · ring
      · linarith only [h.mul_w x y,Nat.mul_le_mul_left a hs.2,
          Nat.mul_le_mul_left a (h.scale a x ys).2,Nat.mul_le_mul_left a hi.2]

theorem Law.lift : Law (readZ f a) (wt w a) := by
  refine ⟨rfl,fun i j => (h.add a i j).1,fun i j => (h.mul a i j).1,?_,rfl,
    fun i j => (h.add a i j).2,fun i j => (h.mul a i j).2,?_,?_⟩
  · intro i; change readZ f a [lit i] = _; simp [readZ,h.val_read]
  · intro i; change wt w a [lit i] = _; simp [wt,h.val_w]
  · intro p
    induction p with
    | nil => exact le_rfl
    | cons i p ih =>
      rw [readZ, wt]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h.ge i) ?_)
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ ih

end

def hash (a y t : ℕ) : Poly → ℤ := readZ (readZ (readZ id t) y) a
def cost (a y t : ℕ) : Poly → ℕ := wt (wt (wt Int.natAbs t) y) a

theorem polyLaw (a y t : ℕ) : Law (hash a y t) (cost a y t) :=
  ((intLaw.lift t).lift y).lift a

def B : ℕ := 2^344
def Y : ℕ := B^18
def A : ℕ := Y^19

end Borcea.Far.Check
