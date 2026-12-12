import Borcea.FarNearCheck
import Borcea.FarPairFast

/-!
# Replay a proposed subdivision without searching the interior nodes

Outer children are the lower and upper pieces after contraction.
Inner children bisect the modulus interval. A positive inner leaf n
proposes a disk bound of n / (128 * 10^7). A zero leaf must have a
strictly negative upper bound for the variance.
-/
namespace Borcea.Far.FiniteSplit

inductive Tree (α : Type) where
  | leaf (value : α)
  | split (left right : Tree α)

abbrev Plan := Tree (Tree ℕ)

namespace Box

def leaf_value (n : ℕ) : ℚ := (n:ℚ)/1280000000

def replay_leaf (disk : DiskTest) (m k h : ℕ) (b : Box) (δ Δ : ℚ) (n : ℕ) : Bool :=
  if n = 0 then decide (b.Vmax h δ Δ < 0) else
  let L := leaf_value n
  let F := clippedFastQ m k h (b.Wup m k) b.om (b.Vmax h δ Δ)
  decide (0 < δ) && disk h k (b.R m k δ) (b.S m k δ) L &&
    decide ((cost m + b.C m k h δ + F) * ((h:ℚ)+1) * Δ < ((m:ℚ)+1)*L)

def replay_inside (disk : DiskTest) (m k h : ℕ) (b : Box) : Tree ℕ → ℚ → ℚ → Bool
  | .leaf n, δ, Δ => replay_leaf disk m k h b δ Δ n
  | .split l r, δ, Δ =>
    replay_inside disk m k h b l δ ((δ+Δ)/2) &&
    replay_inside disk m k h b r ((δ+Δ)/2) Δ

def replay (disk : DiskTest) (m k h : ℕ) : Plan → Box → Bool
  | .leaf t, b =>
    let c := b.contract m k
    replay_inside disk m k h c t (c.deltaLo h) (c.deltaHi h)
  | .split l r, b =>
    let c := b.contract m k
    replay disk m k h l c.bisect.1 && replay disk m k h r c.bisect.2

def check_plan (disk : DiskTest) (m k h : ℕ) (plan : Plan) : Bool :=
  replay disk m k h plan (initial m k)

end Box
end Borcea.Far.FiniteSplit
