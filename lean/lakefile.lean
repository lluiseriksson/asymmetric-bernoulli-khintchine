import Lake
open Lake DSL

package «asym-khintchine» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib AsymKhintchine where
  roots := #[`AsymKhintchine.Basic, `AsymKhintchine.AuditAxioms]
