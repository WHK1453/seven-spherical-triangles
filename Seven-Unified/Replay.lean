import Lean.CoreM
import LeanChecker.Replay

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut mods : NameSet := {}
  let mut thms := 0
  for arg in args do
    let n := arg.toName
    let f ← findOLean n
    let parts ← readModuleDataParts #[f]
    let some (data,_) := parts[0]? | throw <| IO.userError s!"missing data for {n}"
    if n == `Seven.Imports && data.constants.size != 0 then
      throw <| IO.userError "the import list must contain no declarations"
    if data.isModule then
      throw <| IO.userError s!"expected ordinary Lean files, got {n}"
    for imp in data.imports do
      if (`Seven).isPrefixOf imp.module && !mods.contains imp.module then
        throw <| IO.userError s!"missing dependency {imp.module} for {n}"
    mods := mods.insert n
    IO.println s!"Read {n}, {data.constants.size} constants"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"unsafe or partial declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"local axiom {ci.name}"
      if let .thmInfo _ := ci then thms := thms+1
      decls := decls.insert ci.name ci
  unless mods.contains `Seven && mods.contains `Seven.Eight && mods.contains `Seven.Complete && mods.contains `Seven.Unified && thms > 0 do
    throw <| IO.userError "missing project declarations"
  let base : Array Import := #[{module := `Seven.Imports}]
  let (_, s) ← (importModulesCore base).run
  let env ← finalizeImport s base {} 0 false false (isModule := true)
  IO.println s!"Replaying {decls.size} constants, including {thms} theorem declarations"
  discard <| env.replay' decls
  IO.println "LeanChecker.Replay accepted the combined declarations"
