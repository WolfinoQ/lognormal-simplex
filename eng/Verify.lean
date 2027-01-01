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
    `LognormalSimplex.Positive,
    `LognormalSimplex.MomentSpace,
    `LognormalSimplex.MaximalLaw,
    `LognormalSimplex.Mixing,
    `LognormalSimplex.MomentRefinement,
    `LognormalSimplex.Quadratic,
    `LognormalSimplex.Resolvent,
    `LognormalSimplex.Evaluation,
    `LognormalSimplex.Extension,
    `LognormalSimplex.Saturation,
    `LognormalSimplex.InverseLaws,
    `LognormalSimplex.Approximation,
    `LognormalSimplex.Separation,
    `LognormalSimplex.Perturbation,
    `LognormalSimplex.Rational,
    `LognormalSimplex.General,
    `LognormalSimplex.HalfLine,
    `LognormalSimplex.Geometry,
    `LognormalSimplex]

/-- Compiler diagnostics can include absolute paths. Print only our own messages. -/
private def reject {α : Type} (msg : String) : IO α := do
  IO.eprintln msg
  throw <| IO.userError "LognormalSimplex"

private def compilationOrder := projectModules.push `ExpectedStatements

/-- Scan the whole edition, including Lean sources outside the import graph. -/
private def checkSources : IO Unit := do
  let root : System.FilePath := "."
  let mut pending := #[root]
  let mut missing := (compilationOrder.push `Verify).map (modToFilePath root · "lean")
  repeat
    let some dir := pending.back? | break
    pending := pending.pop
    for entry in ← dir.readDir do
      if dir == root && (entry.fileName == ".lake" || entry.fileName == ".git") then
        continue
      match (← entry.path.symlinkMetadata).type with
      | .dir => pending := pending.push entry.path
      | .symlink =>
        reject "Symbolic links are not supported in the source tree."
      | kind =>
        if entry.fileName.toLower.endsWith ".lean" then
          unless kind == .file && missing.contains entry.path do
            reject "Unexpected Lean source. Check the file list in Verify.lean."
          missing := missing.erase entry.path
  if let some path := missing[0]? then
    reject s!"Missing Lean source {path}"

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
  for m in compilationOrder do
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

private def theoremNames : Array Name := #[
    `LognormalSimplex.nieJeSimplex,
    `LognormalSimplex.hamburger,
    `LognormalSimplex.stieltjes,
    `LognormalSimplex.lognormal_multiplicity,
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
    `LognormalSimplex.Refinement.Three.AGK_continuum]

private abbrev Declarations := Std.HashMap Name ConstantInfo

/-- Compare propositions with universe parameters matched by position. -/
private def checkStatements (e : Environment) (items specs : Declarations) : IO Unit := do
  let mut seen : NameSet := {}
  for name in theoremNames do
    let some (.thmInfo thm) := items.get? name
      | reject s!"Expected theorem {name} is missing"
    let key := Name.str `Expected name.getString!
    let some (.defnInfo spec) := specs.get? key
      | reject s!"Missing expected statement for {name}"
    unless spec.type.isProp && !seen.contains key &&
        spec.levelParams.length == thm.levelParams.length do
      reject s!"Invalid statement specification for {name}"
    seen := seen.insert key
    let expected := spec.value.instantiateLevelParams spec.levelParams
      (thm.levelParams.map mkLevelParam)
    let .ok true := Kernel.isDefEq e {} thm.type expected
      | reject s!"Theorem type mismatch for {name}"
  for (name, ci) in specs do
    if ci.type.isProp && !seen.contains name then
      reject s!"Unused expected statement {name}"

/-- Share the set of visited dependencies across all declarations. -/
private def checkAxioms (e : Environment) (items specs : Declarations) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  for group in [items, specs] do
    for (name, _) in group do
      let (_, next) := ((CollectAxioms.collect name).run e).run state
      state := next
      unless state.axioms.all (fun a => allowed.contains a) do
        reject s!"Unexpected axioms for {name} {state.axioms}"
  let used := allowed.filter (fun a => state.axioms.contains a)
  IO.println s!"Axioms used by the proof and expected statements {used}"

private def verifyProject (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify (dir :: ·)
  for m in compilationOrder do
    let path ← IO.FS.realPath (← findOLean m)
    unless path == (← IO.FS.realPath (modToFilePath dir m "olean")) do
      reject s!"Module {m} was loaded from another directory."
  IO.println "Rechecking declarations with the Lean kernel."
  (← IO.getStdout).flush
  let base ← importModules #[
    {module := `Mathlib.Algebra.Order.Interval.Finset.SuccPred},
    {module := `Mathlib.Algebra.Polynomial.Eval.SMul},
    {module := `Mathlib.Analysis.Complex.Polynomial.Basic},
    {module := `Mathlib.Analysis.Convex.Cone.Extension},
    {module := `Mathlib.Analysis.SpecialFunctions.Pow.Real},
    {module := `Mathlib.Data.Int.Interval},
    {module := `Mathlib.Data.Int.SuccPred},
    {module := `Mathlib.Data.Real.Archimedean},
    {module := `Mathlib.MeasureTheory.Constructions.BorelSpace.Order},
    {module := `Mathlib.MeasureTheory.Integral.Bochner.Basic},
    {module := `Mathlib.MeasureTheory.Integral.DominatedConvergence},
    {module := `Mathlib.MeasureTheory.Integral.Lebesgue.Countable},
    {module := `Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real},
    {module := `Mathlib.MeasureTheory.Measure.Dirac},
    {module := `Mathlib.MeasureTheory.Measure.FiniteMeasureExt},
    {module := `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric},
    {module := `Mathlib.MeasureTheory.Measure.Portmanteau},
    {module := `Mathlib.MeasureTheory.Measure.ProbabilityMeasure},
    {module := `Mathlib.MeasureTheory.Measure.Sub},
    {module := `Mathlib.Topology.Algebra.Polynomial},
    {module := `Mathlib.Topology.Instances.ENNReal.Lemmas}] {}
  let built ← importModules #[{module := `ExpectedStatements}] {}
  let extra := built.header.moduleNames.filter fun n => (base.getModuleIdx? n).isNone
  unless extra.size == compilationOrder.size && compilationOrder.all (fun n => extra.contains n) do
    reject "Unexpected project modules."
  let some specIdx := built.getModuleIdx? `ExpectedStatements
    | reject "Missing module ExpectedStatements."
  let mut items : Declarations := {}
  let mut specs : Declarations := {}
  let mut proofs := 0
  for (name, ci) in built.constants do
    if base.constants.contains name then continue
    if ci.isUnsafe || ci.isPartial then
      reject s!"Cannot verify declaration {name}"
    if let .axiomInfo _ := ci then
      reject s!"New axiom {name}"
    if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
      reject s!"Incomplete proof {name}"
    if built.getModuleIdxFor? name == some specIdx then
      specs := specs.insert name ci
      continue
    if let .thmInfo _ := ci then proofs := proofs + 1
    items := items.insert name ci
  let proof ← Environment.replay items base
  let checked ← Environment.replay specs proof
  for group in [items, specs] do
    for (name, _) in group do
      unless (checked.find? name).isSome do
        reject s!"Missing declaration {name}"
  checkStatements checked items specs
  checkAxioms checked items specs
  checkSources
  IO.println s!"Checked {theoremNames.size} theorem types against ExpectedStatements.lean."
  IO.println s!"The Lean kernel verified all project declarations ({projectModules.size} modules)."
  IO.println s!"Verified {items.size} declarations, including {proofs} theorems and auxiliary lemmas."
  IO.println "Verification passed with no new axioms or incomplete proofs."

def main : IO UInt32 := do
  try
    checkSources
    checkTempDir
    IO.FS.withTempDir fun dir => do
      compileProject dir
      verifyProject dir
    return 0
  catch _ =>
    IO.eprintln "Verification failed. See VERIFICATION.md for troubleshooting."
    return 1
