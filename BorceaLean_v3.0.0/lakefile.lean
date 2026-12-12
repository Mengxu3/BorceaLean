import Lake
open Lake DSL

package borcea where
  version := v!"0.1.0"

require "leanprover-community" / "mathlib" @ git "v4.24.0"

@[default_target]
lean_lib Borcea where
  moreLeanArgs := #["-s65536", "-j1", "-DElab.async=false"]
