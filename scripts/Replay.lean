import Lean
import Lean.Replay

open Lean

/-!
One process, one base environment, no concurrent unloading of shared imports.
Replay every declaration from the private parts of all specified Wave modules using the
standard Lean kernel replay API. This is a checker, not an imported proof module.
-/

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map (·.toName)
  unless modules.contains `Wave do
    throw <| IO.userError "Wave root module is required"
  let mut base : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut auxiliaries := 0
  let expectedHelpers := [`Wave.count._unsafe_rec, `Wave.energy._unsafe_rec,
    `Wave.halfDistance._unsafe_rec, `Wave.Bond.area._unsafe_rec]
  for m in modules do
    unless (`Wave).isPrefixOf m do
      throw <| IO.userError s!"unexpected module {m}"
    let fname ← findOLean m
    let server := OLeanLevel.server.adjustFileName fname
    let full := OLeanLevel.private.adjustFileName fname
    unless (← server.pathExists) && (← full.pathExists) do
      throw <| IO.userError s!"missing full module artifacts for {m}"
    let parts ← readModuleDataParts #[fname, server, full]
    unless parts.size == 3 do
      throw <| IO.userError s!"unexpected module layout for {m}"
    -- The final part contains the proofs and private definitions as well.
    let some (md, _) := parts[2]? | throw <| IO.userError "missing private data"
    let some (pub, _) := parts[0]? | throw <| IO.userError "missing public data"
    for im in pub.imports do
      if (`Wave).isPrefixOf im.module then
        unless modules.contains im.module do
          throw <| IO.userError s!"missing dependency {im.module}"
      else if !base.any (fun old => old.module == im.module) then
        base := base.push im
    IO.println s!"{m}: {md.constants.size} declarations"
    for ci in md.constants do
      let name := ci.name
      if ci.isUnsafe || ci.isPartial then
        unless expectedHelpers.contains name do
          throw <| IO.userError s!"unexpected unsafe or partial constant {name}"
        IO.println s!"  not a logical declaration (compiler recursion helper): {name}"
        auxiliaries := auxiliaries + 1
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"axiom declared locally: {name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"placeholder in {name}"
      if declarations.contains name then
        throw <| IO.userError s!"duplicate constant {name}"
      if ci matches .thmInfo _ then proofs := proofs + 1
      declarations := declarations.insert name ci
  unless auxiliaries == expectedHelpers.length do
    throw <| IO.userError "unexpected recursion-helper count"
  IO.println s!"Compiler-only recursion helpers excluded: {auxiliaries}"
  IO.println s!"Replaying {declarations.size} declarations ({proofs} theorems incl. generated) from {modules.length} Wave modules"
  IO.println s!"Base imports: {base.map (·.module)}"
  (← IO.getStdout).flush
  let env ← importModules base {} 0
  for (nm, _) in declarations.toList do
    if (env.find? nm).isSome then
      throw <| IO.userError s!"local declaration already in base environment: {nm}"
  let checked ← env.toKernelEnv.replay declarations
  for (nm, _) in declarations.toList do
    unless (checked.find? nm).isSome do
      throw <| IO.userError s!"missing replayed declaration: {nm}"
  for nm in [`Wave.waveform_theorem, `Wave.affine_entropy, `Wave.exponential_affine, `Wave.Ensemble.uniform_spectrum,
              `Wave.Residual.enclosure, `Wave.Ensemble.recorded_spectrum, `Wave.recordCMI_lub,
              `Wave.Bond.marked_rank, `Wave.Bond.unmarked_rank, `Wave.pinch_dpi_strict,
              `Wave.step_gain, `Wave.adaptive_tail, `Wave.strict_bracket, `Wave.recordCMI_zero_iff] do
    unless declarations.contains nm do
      throw <| IO.userError s!"missing required theorem {nm}"
  IO.println "PASS  Lean.Kernel.Environment.replay accepted every project logic declaration."
