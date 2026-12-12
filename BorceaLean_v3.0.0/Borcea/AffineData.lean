import Borcea.AffineEngine

namespace Borcea.Affine

/-- The certificate is kept in the proof field, separate from the row
values used by subsequent interval computations. -/
structure Certified where
  row : Row
  ok : ∃ p q, row.check p q = true

end Borcea.Affine
