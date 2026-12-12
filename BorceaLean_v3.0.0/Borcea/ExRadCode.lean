import Init

/-! Integer subdivision for the boundary of the critical disk, §11. -/
namespace Borcea.Exterior.Boundary

def N : Int := 65536

def num (strong : Bool) (y p j : Int) : Int :=
  (N*y+p*j)*((if strong then 45*N*y + 26*N^2 else 75*N*y)+50*p*y)
    - 50*p*(2*N+p)*N*y

def den (y : Int) : Int := 100*N^3*y

def score (Y p J : Int) : Int := N^3 + N*Y^2 + 2*N*Y*J - p*(N^2-J^2)

def cell (strong : Bool) (a b z y Y p P j J : Int) : Bool :=
  decide (30*p > b*Y ∨ 30*P < a*y ∨ p*(10*Y+z*N) > 10*N*Y) ||
    decide (score Y p J * (64*den y)^128 ≤
      N^3*(64*den y + min (num strong y p j) (num strong y P j))^128)

def check (strong : Bool) (a b z : Int) :
    Nat → Int → Int → Int → Int → Int → Int → Bool
  | 0, y,Y,p,P,j,J => cell strong a b z y Y p P j J
  | k+1, y,Y,p,P,j,J =>
    cell strong a b z y Y p P j J ||
      (if max (3*(P-p)) (J-j) ≤ Y-y then
        let m := (y+Y)/2
        check strong a b z k y m p P j J && check strong a b z k m Y p P j J
      else if 3*(P-p) ≤ J-j then
        let m := (j+J)/2
        check strong a b z k y Y p P j m && check strong a b z k y Y p P m J
      else
        let m := (p+P)/2
        check strong a b z k y Y p m j J && check strong a b z k y Y m P j J)

end Borcea.Exterior.Boundary
