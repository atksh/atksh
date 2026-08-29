import Lake
open Lake DSL

package «singular_ptq_lean» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib SingularPTQ where
  srcDir := "."
