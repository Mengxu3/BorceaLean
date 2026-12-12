import Mathlib.Data.Nat.Sqrt

/-! A bounded Newton iteration whose result is checked before use.
The fallback covers arbitrary natural numbers. -/
namespace Borcea.Exterior

def rootGuess (n : ℕ) : ℕ → ℕ
  | 0 =>
    if n < 2^20 then 2^10 else if n < 2^40 then 2^20 else if n < 2^60 then 2^30
    else if n < 2^80 then 2^40 else if n < 2^100 then 2^50 else 2^60
  | k+1 =>
    let x := rootGuess n k
    let y := (x+n/x)/2
    if y < x then y else x

def fastRoot (n : ℕ) : ℕ :=
  let x := rootGuess n 20
  if x^2 ≤ n ∧ n < (x+1)^2 then x else Nat.sqrt n

end Borcea.Exterior
