module

public import Lean

public section

/-!
This program imports only Lean at elaboration time. It loads the proof as data,
checks the origin of the trusted constant, and asks the kernel to compare each
theorem type to an expression built from the constant and four natural numbers.
It then walks the actual declaration bodies, independently of printed axiom lists.
-/
open Lean

private def origin (env : Environment) (decl expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? decl
    | throw <| IO.userError s!"Missing declaration {decl}"
  unless env.header.moduleNames[idx.toNat]? == some expected do
    throw <| IO.userError s!"Unexpected origin for {decl}, expected {expected}"

private def inspectDependencies (env : Environment) (targets : Array Name) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := targets
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing dependency {n}"
    if let .axiomInfo _ := info then
      unless allowed.contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      axioms := axioms.push n
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"Walked {seen.size} declarations. Axioms {axioms.qsort Name.lt}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `AsStated}] {}
  let ref := `LeapsInBounds.MatMulRank.LowerBound
  origin env ref `LeapsInBounds.Statements.MatMulRank
  let target := mkApp4 (mkConst ref) (mkRawNatLit 4) (mkRawNatLit 4)
    (mkRawNatLit 4) (mkRawNatLit 40)
  let decls := #[(`MatrixRankCertificate.exactLower40, `Rank40Solution),
                 (`MatrixRankCertificate.asStated40, `AsStated)]
  for (name, mod) in decls do
    origin env name mod
    let some (.thmInfo t) := env.toKernelEnv.find? name
      | throw <| IO.userError s!"Expected a theorem {name}"
    unless t.levelParams.isEmpty && Kernel.isDefEqGuarded env {} t.type target do
      throw <| IO.userError s!"Type mismatch at {name}"
    IO.println s!"Kernel type match for {name} against {target}"
  inspectDependencies env (decls.map Prod.fst)
