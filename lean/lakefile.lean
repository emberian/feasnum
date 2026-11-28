import Lake
open Lake DSL

package Feasnum where
  moreLeanArgs := #["-j1", "-DElab.async=false"]

@[default_target]
lean_lib Feasnum
