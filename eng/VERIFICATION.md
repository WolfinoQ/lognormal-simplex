# How to verify the proof in Lean 4

[Lognormal Simplex](../README.md) · [Slovenčina](../sk/VERIFICATION.md) · **English**

[Overview](README.md) · [Written proof](PROOF.md) · [Exact statement](LognormalSimplex.lean) · [Credits](REFERENCES.md)

## Reproducing the verification

Download and extract the source ZIP or clone the repository. You need Git even when starting from a ZIP, because Lake fetches the dependencies using Git. Install the Lean version manager [Elan](https://lean-lang.org/install/). With Git, `curl` and `tar` on your path, enter the English directory from the repository root with `cd eng`. Run the following commands in the directory containing `lean-toolchain`. The first run needs internet access and several gigabytes of free disk space. Elan selects the Lean release specified by the project. Python and a virtual environment are unnecessary. Keep the supplied [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) unchanged.

**1. Prepare the library.** For this version, two Mathlib modules and their dependencies cover all 13 direct imports of the project.

~~~sh
lake exe cache get Mathlib.MeasureTheory.Measure.Portmanteau Mathlib.MeasureTheory.Measure.Sub
~~~

If the matching version of Mathlib is already available in the project, proceed to step 2. The [cache help for this version](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Cache/Main.lean) explains how to select modules. See the [Lean community guide](https://leanprover-community.github.io/install/project.html) for general setup instructions.

**2. Run the verification from source.** No prior build of Lognormal Simplex is necessary.

~~~sh
lake env lean --run Verify.lean
~~~

[Verify.lean](Verify.lean) checks the selected edition in three steps.

1. **Check the source files.** The verifier expects 18 Lean files in this edition, including the 16 proof modules, [ExpectedStatements.lean](ExpectedStatements.lean) and the verifier itself. It checks the file list recursively before compilation and again before reporting success. Only the top-level `.lake` and `.git` entries are skipped. Missing or extra `.lean` files and symbolic links in the scanned tree cause verification to fail.
2. **Recheck the proofs.** The verifier compiles the proof modules and the expected statements one at a time with two threads in a fresh temporary directory. It checks where each module was loaded from and submits the declarations to the Lean kernel again using [`Lean.Environment.replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean). It rejects new axioms, incomplete proofs and declarations marked `unsafe` or `partial`. Across all these declarations it permits only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
3. **Compare the statements.** For each of 27 theorems the kernel checks that its type is definitionally equal to the expected proposition. For example, replacing the conclusion of `nieJeSimplex` with `True` fails even if the theorem name and axioms stay the same. The five conclusions in the table below are stated separately using only Mathlib and local definitions in `ExpectedStatements.lean`. The other 22 statements also use definitions from the proof modules.

A successful run exits with code zero. After the list of axioms, this version prints

~~~text
Checked 27 theorem types against ExpectedStatements.lean.
The Lean kernel verified all project declarations (16 modules).
Verified 260 declarations, including 194 theorems and auxiliary lemmas.
Verification passed with no new axioms or incomplete proofs.
~~~

The counts refer to the 16 proof modules, including compiler-generated declarations. The expected statements are checked separately. Verification relies on the same Lean kernel, the imported libraries, the verifier and the expected statements. Comparing the formalization with the published question still requires mathematical review. Verification cannot establish historical priority.

## What Lean checks

[LognormalSimplex.lean](LognormalSimplex.lean) spells out the main statement without project abbreviations for the moments, extreme points, measurable space or representation. When comparing it with [equation (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) and the [question on p. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46), check the following details.

* `ℝ≥0` includes zero. The index `n : ℕ` includes the zeroth moment. The condition `Integrable` explicitly requires integrability.
* In this file, `E` is the type of extreme points, denoted by `ext K` in the written proof. The expression `borel E` uses the Borel structure of the subspace for the weak topology.
* `¬ ∀ ν ∈ S, ∃! ρ …` negates the requirement that **every** measure have **exactly one** representation. To infer that some measure has two distinct representations, one still needs the existence of at least one representation for every measure.

| Theorem | Content and hypotheses |
|---|---|
| [`LognormalSimplex.nieJeSimplex`](LognormalSimplex.lean) | Negative answer for every real $c>1$. Equality of mixtures is tested on all Borel sets. |
| [`AGK_family`](LognormalSimplex/WeakBorel.lean) | An arbitrary measurable parameter space and a family in $V_c$ whose evaluations on each Borel set are measurable. |
| [`AGK_barycentre`](LognormalSimplex/Barycentre.lean) | The same negative answer when tested against bounded continuous real functions. |
| [`no_common_maximum`](LognormalSimplex/Dominance.lean) | Some pair of measures in the moment cone has no greatest common lower bound in that cone. |
| [`AGK_continuum`](LognormalSimplex/Continuum.lean) | **If** every measure has a representation, **then** for some measure there is an injection from $[0,1]$ into the set of its representations. |

Both language editions use exactly the same theorem names so that the proofs can be compared directly. The last four names belong to the namespace `LognormalSimplex.Refinement.Three`. The [classical theorem used in § 5](PROOF.md#example) supplies the existence hypothesis in the last row. The written proof covers compactness, the application of Choquet's theorem, a specific measure with multiple representations and the [extension to other moment problems](PROOF.md#general).

## From the written proof to the code

| Step in the proof | Source files |
|---|---|
| Four-cell table and intrinsic order | [Refinement](LognormalSimplex/Refinement.lean), [ConeOrder](LognormalSimplex/ConeOrder.lean), [MomentCone](LognormalSimplex/MomentCone.lean) |
| Measurable mixtures and the passage from probabilities to finite measures | [Representation](LognormalSimplex/Representation.lean), [WeakBorel](LognormalSimplex/WeakBorel.lean) |
| Two linear equations, cancellation of the moment changes and the contradiction in one cell | [Triple](LognormalSimplex/Triple.lean), especially `coefficients`, `annihilates`, `two_tests` and `bad_cell` |
| Locations, weights, index shift and the sixth root of $c$ | [Atoms](LognormalSimplex/Atoms.lean), [Parameters](LognormalSimplex/Parameters.lean) |
| Series convergence, moment equations and the passage to measures | [Bilateral](LognormalSimplex/Bilateral.lean), [AtomicCone](LognormalSimplex/AtomicCone.lean), [ZBridge](LognormalSimplex/ZBridge.lean), [GridMeasure](LognormalSimplex/GridMeasure.lean) |

Lemma 3 in the written proof uses normalized measures and a general $z$. Lean works with grid weights before dividing by their sum and takes $z=-1$. Thus the first equation for the coefficients also contains the masses of the individual grids. The theorem `AGK58_eq` identifies the prescribed moment $\sqrt{c^{n^2}}$ with the real power $c^{n^2/2}$.

## Troubleshooting and privacy

* If a download fails, check your connection and free disk space, then repeat step 1 in the same directory. Check `lake --version` there to confirm that it uses Lean 4.24.0.
* If the source list differs, check for missing files and extra `.lean` files, including backup copies. To inspect a type mismatch, compare the named theorem with its counterpart in [ExpectedStatements.lean](ExpectedStatements.lean).
* If verification fails, check that the temporary directory exists and is writable. The verifier reports which module it is compiling and suppresses raw compiler output because errors can contain local paths. For more detail, run `lake build LognormalSimplex` locally and then `lake env lean ExpectedStatements.lean`. A successful build alone does not run the kernel replay in step 2.
* The verifier uses the Lean search path and the temporary directory. It has no upload step. Dependency downloads contact external servers. Elan, Git, Lake and the compiler can include local paths in their own diagnostics. Review logs and screenshots before sharing them.

## Reproducibility

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). We tested both editions with a fresh Lean installation in an isolated profile. All nine dependency revisions matched the supplied manifests.

To repeat two failure tests, use separate copies of the edition. In one copy, add an empty `Extra.lean` file next to the verifier. In the other, replace the conclusion and proof of `nieJeSimplex` with `True := (And.intro True.intro (AGK_original c hc)).left`, keeping the parameters and expected statement unchanged. Run step 2 in each copy. The first run should stop before compilation. The second should report a type mismatch for `LognormalSimplex.nieJeSimplex`. Both should exit with code 1.
