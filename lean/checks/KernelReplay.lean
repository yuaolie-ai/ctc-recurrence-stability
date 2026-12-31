import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Recheck the project declarations against a fresh environment containing
only external dependencies. Run after the build, with a list of module names. -/
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [file] := args | throw <| IO.userError "expected a module-list file"
  let names := ((← IO.FS.readFile file).splitOn "\n").map String.trim |>.filter (· != "")
  let modules := names.map String.toName
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut kept : Array CompactedRegion := #[]
  let mut chunks : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut thms := 0
  let mut repeated := 0
  let mut skipped := 0
  for mod in modules do
    let (m, region) ← readModuleData (← findOLean mod)
    kept := kept.push region
    for dep in m.imports do
      if !modules.contains dep.module && !imports.any (fun i => i.module == dep.module) then
        imports := imports.push dep
    let mut piece : Std.HashMap Name ConstantInfo := {}
    for c in m.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if let some old := constants[c.name]? then
        if c.type != old.type || c.levelParams != old.levelParams then
          throw <| IO.userError s!"Duplicate with different type {c.name}"
        repeated := repeated + 1
        continue
      if c matches .thmInfo _ then
        thms := thms + 1
      if !c.isUnsafe && !c.isPartial && (c matches .axiomInfo _) then
        IO.println s!"Unexpected safe axiom {c.name} in {mod}"
        throw <| IO.userError "See unexpected axiom"
      constants := constants.insert c.name c
      piece := piece.insert c.name c
    chunks := chunks.push (mod, piece)
  IO.println s!"Loaded {kept.size} project modules with {constants.size} declarations ({thms} theorem entries, including generated lemmas)."
  IO.println s!"External direct imports: {imports.size}. Unsafe/partial entries excluded by replay: {skipped}. Identical-name/type repeats: {repeated}."
  let env ← importModules imports {}
  for n in modules do
    if env.header.moduleNames.contains n then
      throw <| IO.userError s!"Unexpected trusted project import {n}"
  for (n,_) in constants.toList do
    if env.contains n then
      throw <| IO.userError s!"Name already present {n}"
  IO.println "No project module or declaration in the starting environment. Replaying..."
  (← IO.getStdout).flush
  -- Reset the elaborator's local-name trie between original modules.
  -- Carry the full kernel environment forward without adding unchecked entries.
  let mut checked := env
  let mut i := 0
  for (mod, piece) in chunks do
    checked ← (Environment.ofKernelEnv checked.toKernelEnv).replay piece
    i := i + 1
    if i % 30 == 0 || i == chunks.size then
      IO.println s!"Replayed {i} modules (through {mod})."
      (← IO.getStdout).flush
  let mut st : CollectAxioms.State := {}
  for (n,c) in constants.toList do
    if !c.isUnsafe && !c.isPartial then
      unless (checked.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing after replay: {n}"
      let (_, next) := ((CollectAxioms.collect n).run checked).run st
      st := next
  IO.println s!"Transitive axiom union: {st.axioms}"
  for n in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  IO.println s!"Kernel replay passed for {constants.size} project declarations."
