import Lean

/-!
# Samostatná kontrola dôkazu

Po príprave knižnice Mathlib spustite z koreňa projektu `lake env lean --run Verify.lean`.
Každý modul sa preloží do nového dočasného adresára. Potom jadro znova overí
deklarácie projektu nad importmi z Mathlib. Používame funkciu `Lean.Environment.replay`
z modulu `Lean.Replay` od Kim Morrison. Tento program nie je súčasťou matematického dôkazu.
-/

open Lean

/-- Moduly v poradí potrebnom na preklad. -/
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

/-- Diagnostika prekladača môže obsahovať úplné cesty. Vypisujeme len vlastné hlásenia. -/
private def reject {α : Type} (msg : String) : IO α := do
  IO.eprintln msg
  throw <| IO.userError "LognormalSimplex"

private def compilationOrder := projectModules.push `ExpectedStatements

/-- Prejdeme celé jazykové vydanie vrátane súborov Lean mimo grafu importov. -/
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
        reject "V zdrojovom strome nie sú podporované symbolické odkazy."
      | kind =>
        if entry.fileName.toLower.endsWith ".lean" then
          unless kind == .file && missing.contains entry.path do
            reject "Neočakávaný zdrojový súbor Lean. Skontrolujte zoznam vo Verify.lean."
          missing := missing.erase entry.path
  if let some path := missing[0]? then
    reject s!"Chýba zdrojový súbor Lean {path}"

private def checkTempDir : IO Unit := do
  let keys := if System.Platform.isWindows then ["TMP", "TEMP", "TMPDIR"] else ["TMPDIR"]
  for key in keys do
    if let some value ← IO.getEnv key then
      if !value.isEmpty then
        unless ← (System.FilePath.mk value).isDir do
          reject "Skontrolujte nastavenie dočasného priečinka."
        return ()

private def compileProject (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / "LognormalSimplex")
  let lean ← IO.appPath
  let searchDirs := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "")
  let env := #[("LEAN_PATH", some (System.SearchPath.toString (dir :: searchDirs)))]
  for m in compilationOrder do
    let src := modToFilePath "." m "lean"
    let dst := modToFilePath dir m "olean"
    IO.println s!"Prekladám {m}"
    (← IO.getStdout).flush
    let child ← IO.Process.spawn {
      cmd := lean.toString
      args := #["-j2", "-DwarningAsError=true", "-o", dst.toString, src.toString]
      env := env
      stdin := .null
      stdout := .null
      stderr := .null }
    unless (← child.wait) == 0 do
      reject s!"Preklad modulu {m} zlyhal."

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

/-- Porovnávame výroky. Parametre univerz spárujeme podľa poradia. -/
private def checkStatements (e : Environment) (items specs : Declarations) : IO Unit := do
  let mut seen : NameSet := {}
  for name in theoremNames do
    let some (.thmInfo thm) := items.get? name
      | reject s!"Chýba očakávaná veta {name}"
    let key := Name.str `Expected name.getString!
    let some (.defnInfo spec) := specs.get? key
      | reject s!"Chýba očakávané znenie vety {name}"
    unless spec.type.isProp && !seen.contains key &&
        spec.levelParams.length == thm.levelParams.length do
      reject s!"Neplatná špecifikácia vety {name}"
    seen := seen.insert key
    let expected := spec.value.instantiateLevelParams spec.levelParams
      (thm.levelParams.map mkLevelParam)
    let .ok true := Kernel.isDefEq e {} thm.type expected
      | reject s!"Typ vety {name} sa nezhoduje s očakávaným znením."
  for (name, ci) in specs do
    if ci.type.isProp && !seen.contains name then
      reject s!"Nepoužité očakávané znenie {name}"

/-- Pre všetky deklarácie používame spoločnú množinu navštívených závislostí. -/
private def checkAxioms (e : Environment) (items specs : Declarations) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  for group in [items, specs] do
    for (name, _) in group do
      let (_, next) := ((CollectAxioms.collect name).run e).run state
      state := next
      unless state.axioms.all (fun a => allowed.contains a) do
        reject s!"Neočakávané axiómy v {name} {state.axioms}"
  let used := allowed.filter (fun a => state.axioms.contains a)
  IO.println s!"Axiómy použité v dôkaze a očakávaných zneniach {used}"

private def verifyProject (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify (dir :: ·)
  for m in compilationOrder do
    let path ← IO.FS.realPath (← findOLean m)
    unless path == (← IO.FS.realPath (modToFilePath dir m "olean")) do
      reject s!"Modul {m} pochádza z iného adresára."
  IO.println "Znova overujem deklarácie jadrom Lean."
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
    reject "Neočakávané moduly v projekte."
  let some specIdx := built.getModuleIdx? `ExpectedStatements
    | reject "Chýba modul ExpectedStatements."
  let mut items : Declarations := {}
  let mut specs : Declarations := {}
  let mut proofs := 0
  for (name, ci) in built.constants do
    if base.constants.contains name then continue
    if ci.isUnsafe || ci.isPartial then
      reject s!"Neoveriteľná deklarácia {name}"
    if let .axiomInfo _ := ci then
      reject s!"Nová axióma {name}"
    if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
      reject s!"Neúplný dôkaz {name}"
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
        reject s!"Chýba deklarácia {name}"
  checkStatements checked items specs
  checkAxioms checked items specs
  checkSources
  IO.println s!"Počet typov viet overených podľa ExpectedStatements.lean je {theoremNames.size}."
  IO.println s!"Jadro Lean overilo všetky deklarácie projektu ({projectModules.size} modulov)."
  IO.println s!"Počet deklarácií je {items.size}, z toho {proofs} viet vrátane pomocných."
  IO.println "Kontrola prešla bez nových axióm a bez nedokončených dôkazov."

def main : IO UInt32 := do
  try
    checkSources
    checkTempDir
    IO.FS.withTempDir fun dir => do
      compileProject dir
      verifyProject dir
    return 0
  catch _ =>
    IO.eprintln "Overenie zlyhalo. Riešenie problémov je v súbore VERIFICATION.md."
    return 1
