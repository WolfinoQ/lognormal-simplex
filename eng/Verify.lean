import Lean

/-!
# Standalone proof verification

Once Mathlib is available, run `lake env lean --run Verify.lean` from the project directory.
The program compiles every module into a fresh temporary directory. The kernel then rechecks
the project declarations against the Mathlib imports using `Lean.Environment.replay` from
Kim Morrison's `Lean.Replay` module. This program is separate from the mathematical proof.
-/

open Lean

/-- Modules in compilation order. -/
private def projectModules : Array Name := #[
    `LognormalSimplex.Refinement,
    `LognormalSimplex.Triple,
    `LognormalSimplex.Atoms,
    `LognormalSimplex.Bilateral,
    `LognormalSimplex.AtomicCone,
    `LognormalSimplex.Parameters,
    `LognormalSimplex.ZBridge,
    `LognormalSimplex.ConeOrder,
    `LognormalSimplex.MomentCone,
    `LognormalSimplex.GridMeasure,
    `LognormalSimplex.Representation,
    `LognormalSimplex.WeakBorel,
    `LognormalSimplex.Dominance,
    `LognormalSimplex.Barycentre,
    `LognormalSimplex.Continuum,
    `LognormalSimplex]

/-- Compiler diagnostics can include absolute paths. Print only our own messages. -/
private def reject {α : Type} (msg : String) : IO α := do
  IO.eprintln msg
  throw <| IO.userError "LognormalSimplex"

private def checkTempDir : IO Unit := do
  let keys := if System.Platform.isWindows then ["TMP", "TEMP", "TMPDIR"] else ["TMPDIR"]
  for key in keys do
    if let some value ← IO.getEnv key then
      if !value.isEmpty then
        unless ← (System.FilePath.mk value).isDir do
          reject "Check the temporary directory settings."
        return ()

private def compileProject (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / "LognormalSimplex")
  let lean ← IO.appPath
  let searchDirs := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "")
  let env := #[("LEAN_PATH", some (System.SearchPath.toString (dir :: searchDirs)))]
  for m in projectModules do
    let src := modToFilePath "." m "lean"
    let dst := modToFilePath dir m "olean"
    IO.println s!"Compiling {m}"
    (← IO.getStdout).flush
    let child ← IO.Process.spawn {
      cmd := lean.toString
      args := #["-j2", "-DwarningAsError=true", "-o", dst.toString, src.toString]
      env := env
      stdin := .null
      stdout := .null
      stderr := .null }
    unless (← child.wait) == 0 do
      reject s!"Compilation of {m} failed."

private def checkAxioms (e : Environment) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let ctx : Core.Context := { fileName := "Verify.lean", fileMap := default }
  for n in [`LognormalSimplex.nieJeSimplex, `LognormalSimplex.Refinement.Three.AGK_family,
            `LognormalSimplex.Refinement.Three.AGK_barycentre, `LognormalSimplex.Refinement.Three.no_common_maximum,
            `LognormalSimplex.Refinement.Three.AGK_continuum] do
    let (ax, _) ← Core.CoreM.toIO (Lean.collectAxioms n) ctx { env := e }
    unless ax.all (fun a => allowed.contains a) do
      reject s!"Unexpected axioms for {n} {ax}"
    IO.println s!"Axioms of {n} {ax}"

private def verifyProject (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify (dir :: ·)
  for m in projectModules do
    let path ← IO.FS.realPath (← findOLean m)
    unless path == (← IO.FS.realPath (modToFilePath dir m "olean")) do
      reject s!"Module {m} was loaded from another directory."
  IO.println "Rechecking declarations with the Lean kernel."
  let base ← importModules #[
    {module := `Mathlib.Algebra.Order.Interval.Finset.SuccPred},
    {module := `Mathlib.Analysis.SpecialFunctions.Pow.Real},
    {module := `Mathlib.Data.Int.Interval},
    {module := `Mathlib.Data.Int.SuccPred},
    {module := `Mathlib.Data.Real.Archimedean},
    {module := `Mathlib.MeasureTheory.Constructions.BorelSpace.Order},
    {module := `Mathlib.MeasureTheory.Integral.Bochner.Basic},
    {module := `Mathlib.MeasureTheory.Integral.Lebesgue.Countable},
    {module := `Mathlib.MeasureTheory.Measure.Dirac},
    {module := `Mathlib.MeasureTheory.Measure.Portmanteau},
    {module := `Mathlib.MeasureTheory.Measure.ProbabilityMeasure},
    {module := `Mathlib.MeasureTheory.Measure.Sub},
    {module := `Mathlib.Topology.Instances.ENNReal.Lemmas}] {}
  let built ← importModules #[{module := `LognormalSimplex}] {}
  let extra := built.header.moduleNames.filter fun n => !base.header.moduleNames.contains n
  unless extra.size == projectModules.size && projectModules.all (fun n => extra.contains n) do
    reject "Unexpected project modules."
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for (name,ci) in built.constants do
    if base.constants.contains name then continue
    if ci.isUnsafe || ci.isPartial then
      reject s!"Cannot verify declaration {name}"
    if let .axiomInfo _ := ci then
      reject s!"New axiom {name}"
    if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
      reject s!"Incomplete proof {name}"
    if let .thmInfo _ := ci then proofs := proofs + 1
    items := items.insert name ci
  let checked ← Environment.replay items base
  for (name, _) in items do
    unless (checked.find? name).isSome do
      reject s!"Missing declaration {name}"
  for name in [
      `LognormalSimplex.nieJeSimplex,
      `LognormalSimplex.Refinement.Tests.obstruction,
      `LognormalSimplex.Refinement.Family.no_refines,
      `LognormalSimplex.Refinement.ZSum.iff_tsum,
      `LognormalSimplex.Refinement.refines_of_meets,
      `LognormalSimplex.Refinement.Three.site_injective,
      `LognormalSimplex.Refinement.Three.shift_identity,
      `LognormalSimplex.Refinement.Three.recurrence,
      `LognormalSimplex.Refinement.Three.atomic_failure,
      `LognormalSimplex.Refinement.Three.cone_eq,
      `LognormalSimplex.Refinement.Three.pack_iff,
      `LognormalSimplex.Refinement.Three.transfer,
      `LognormalSimplex.Refinement.Three.no_refinement,
      `LognormalSimplex.Refinement.Three.no_meets,
      `LognormalSimplex.Refinement.Three.AGK,
      `LognormalSimplex.Refinement.Three.no_unique_family,
      `LognormalSimplex.Refinement.Three.boundary_measurable,
      `LognormalSimplex.Refinement.Three.AGK_weakBorel,
      `LognormalSimplex.Refinement.Three.AGK_family,
      `LognormalSimplex.Refinement.Three.AGK58_eq,
      `LognormalSimplex.Refinement.Three.AGK_original,
      `LognormalSimplex.Refinement.Three.no_common_maximum,
      `LognormalSimplex.Refinement.Three.barycentre_iff,
      `LognormalSimplex.Refinement.Three.AGK_barycentre,
      `LognormalSimplex.Refinement.Three.segment_injective,
      `LognormalSimplex.Refinement.Three.continuum_family,
      `LognormalSimplex.Refinement.Three.AGK_continuum] do
    let some (.thmInfo _) := checked.find? name
      | reject s!"Expected theorem {name} is missing"
  checkAxioms checked
  IO.println s!"The Lean kernel verified all project declarations ({extra.size} modules)."
  IO.println s!"Verified {items.size} declarations, including {proofs} theorems and auxiliary lemmas."
  IO.println "Verification passed with no new axioms or incomplete proofs."

def main : IO UInt32 := do
  try
    checkTempDir
    IO.FS.withTempDir fun dir => do
      compileProject dir
      verifyProject dir
    return 0
  catch _ =>
    IO.eprintln "Verification failed. See VERIFICATION.md for troubleshooting."
    return 1
