# How to verify the proof in Lean 4

[Lognormal Simplex](../README.md) · [Slovenčina](../sk/VERIFICATION.md) · **English**

[Overview](README.md) · [Written proof](PROOF.md) · [Theorem statements](LognormalSimplex.lean) · [Direct proof of Section 6](#section6) · [References and credits](REFERENCES.md)

## Reproducing the verification

Clone the repository or extract the source ZIP. Run the checks in **one** edition. The English instructions below assume you start in the repository root.

* **Tools.** Install [Elan](https://lean-lang.org/install/) and make sure `git`, `curl` and `tar` are available in your terminal. Lake needs Git even if you downloaded a ZIP. You do not need Python or a virtual environment.
* **First run.** Allow several gigabytes of free disk space and an internet connection to download Lean and the dependencies.
* **Working directory.** Run `cd eng`. Keep [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) unchanged. They select Lean 4.24.0 and the dependency revisions.

### 1. Prepare Mathlib

If the matching version of Mathlib is already built in this edition, go to step 2. Otherwise, run the following command. The five modules and their dependencies cover all 21 direct Mathlib imports.

~~~sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Measure.FiniteMeasureExt Mathlib.MeasureTheory.Measure.LevyProkhorovMetric Mathlib.MeasureTheory.Measure.Sub
~~~

The [cache help for this version](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Cache/Main.lean) explains how to select modules. See the [Lean community guide](https://leanprover-community.github.io/install/project.html) for general setup instructions.

### 2. Verify the proof from source

Run this command in the same directory. The verifier builds Lognormal Simplex itself.

~~~sh
lake env lean --run Verify.lean
~~~

[Verify.lean](Verify.lean) checks the selected edition in three steps.

1. **Check the source files.** The verifier expects 36 Lean files in this edition, including the 34 proof modules, [ExpectedStatements.lean](ExpectedStatements.lean) and the verifier itself. It checks the file list recursively before compilation and again before reporting success. Only the top-level `.lake` and `.git` entries are skipped. Missing or extra `.lean` files and symbolic links in the scanned tree cause verification to fail.
2. **Recheck the proofs.** The verifier compiles the proof modules and the expected statements one at a time with two threads in a fresh temporary directory. It checks where each module was loaded from and submits the declarations to the Lean kernel again using [`Lean.Environment.replay`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean). It rejects new axioms, incomplete proofs and declarations marked `unsafe` or `partial`. Across all these declarations it permits only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
3. **Compare the statements.** For each of 30 theorems the kernel checks that its type is definitionally equal to the expected proposition. For example, replacing the conclusion of `nieJeSimplex` with `True` fails even if the theorem name and axioms stay the same. The eight conclusions in the table below are stated separately using only Mathlib and local definitions in `ExpectedStatements.lean`. The other 22 statements also use definitions from the proof modules.

A successful run exits with code zero. After the list of axioms, this version prints

~~~text
Checked 30 theorem types against ExpectedStatements.lean.
The Lean kernel verified all project declarations (34 modules).
Verified 640 declarations, including 497 theorems and auxiliary lemmas.
Verification passed with no new axioms or incomplete proofs.
~~~

The declaration counts include compiler-generated declarations from all 34 proof modules. The expected statements are checked separately. Verification relies on the same Lean kernel, the imported libraries, the verifier and the expected statements. Comparing the formalization with the published question still requires mathematical review. Verification cannot establish historical priority.

## What Lean checks

[LognormalSimplex.lean](LognormalSimplex.lean) spells out the main statement without project abbreviations for the moments, extreme points, measurable space or representation. When comparing it with [equation (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) and the [question on p. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46), check the following details.

* `ℝ≥0` includes zero. The index `n : ℕ` includes the zeroth moment. The condition `Integrable` explicitly requires integrability.
* In this file, `E` is the type of extreme points, denoted by `ext K` in the written proof. The expression `borel E` uses the Borel structure of the subspace for the weak topology.
* `¬ ∀ ν ∈ S, ∃! ρ …` negates the requirement that **every** measure have **exactly one** representation. The proof of `lognormal_multiplicity` supplies existence for every measure and uses it to obtain a whole interval of representations for one measure.

| Theorem | Content and hypotheses |
|---|---|
| [`LognormalSimplex.nieJeSimplex`](LognormalSimplex.lean) | Negative answer for every real $c>1$. Equality of mixtures is tested on all Borel sets. |
| [`LognormalSimplex.lognormal_multiplicity`](LognormalSimplex.lean) | For every $c>1$, some member of $V_c$ has at least a continuum of distinct representations. The only hypothesis is $c>1$. |
| [`LognormalSimplex.hamburger`](LognormalSimplex.lean) | Section 6 for probabilities on $\mathbb R$, given any sequence of moments with at least one solution. |
| [`LognormalSimplex.stieltjes`](LognormalSimplex.lean) | Section 6 for probabilities on $[0,\infty)$ under the same existence hypothesis. Mass at zero is allowed. |
| [`AGK_family`](LognormalSimplex/WeakBorel.lean) | No family in $V_c$ with measurable evaluations on every Borel set gives every solution a unique representation, whatever the measurable parameter space. |
| [`AGK_barycentre`](LognormalSimplex/Barycentre.lean) | The same negative answer when tested against bounded continuous real functions. |
| [`no_common_maximum`](LognormalSimplex/Dominance.lean) | Some pair of measures in the moment cone has no greatest common lower bound in that cone. |
| [`AGK_continuum`](LognormalSimplex/Continuum.lean) | **If** every measure has a representation, **then** for some measure there is an injection from $[0,1]$ into the set of its representations. |

The names agree in both editions. The last four names belong to `LognormalSimplex.Refinement.Three`. The premise of `AGK_continuum` is proved in [`HalfLine.hasReprPos`](LognormalSimplex/HalfLine.lean) and applied in `lognormal_multiplicity`. The [specific equal-weight example in § 5](PROOF.md#example) has a written proof. The Lean conclusion about multiplicity is existential.

In the two statements for § 6, `S.Nonempty` requires at least one solution of the moment problem. Existence of a representing probability on the extreme boundary is **proved for every solution**. The formulas assert that every solution has exactly one such representation if and only if there is exactly one solution. If there are two different solutions, an injective family indexed by $[0,1]$ represents one and the same solution.

## From the written proof to the code

| Step in the proof | Source files |
|---|---|
| Four-cell table and intrinsic order | [Refinement](LognormalSimplex/Refinement.lean), [ConeOrder](LognormalSimplex/ConeOrder.lean), [MomentCone](LognormalSimplex/MomentCone.lean) |
| Measurable mixtures and the passage from probabilities to finite measures | [Representation](LognormalSimplex/Representation.lean), [WeakBorel](LognormalSimplex/WeakBorel.lean) |
| Two linear equations, cancellation of the moment changes and the contradiction in one cell | [Triple](LognormalSimplex/Triple.lean), especially `coefficients`, `annihilates`, `two_tests` and `bad_cell` |
| Locations, weights, index shift and the sixth root of $c$ | [Atoms](LognormalSimplex/Atoms.lean), [Parameters](LognormalSimplex/Parameters.lean) |
| Series convergence, moment equations and the passage to measures | [Bilateral](LognormalSimplex/Bilateral.lean), [AtomicCone](LognormalSimplex/AtomicCone.lean), [ZBridge](LognormalSimplex/ZBridge.lean), [GridMeasure](LognormalSimplex/GridMeasure.lean) |

Lemma 3 in the written proof uses normalized measures and a general $z$. Lean works with grid weights before dividing by their sum and takes $z=-1$. Thus the first equation for the coefficients also contains the masses of the individual grids. The theorem `AGK58_eq` identifies the prescribed moment $\sqrt{c^{n^2}}$ with the real power $c^{n^2/2}$.

<a id="section6"></a>

## How Lean proves Section 6

The [written proof](PROOF.md#general) uses three N-extremal solutions. The formal proof reaches the same conclusion by constructing three measures and separating their contributions with a sequence of continuous tests. It requires no parametrization theorem. See [earlier results related to this argument](REFERENCES.md#prior6).

**1. Establish existence.** Let $L$ be the common integral on polynomials. [Positive](LognormalSimplex/Positive.lean) and [MomentSpace](LognormalSimplex/MomentSpace.lean) show that a limit of the integrals of bounded continuous functions can be realized by a probability measure retaining all the prescribed moments. This gives weak compactness. [MaximalLaw](LognormalSimplex/MaximalLaw.lean) chooses a representing law maximal for the order given by integrals of continuous convex tests. The squares of a countable separating family detect nontrivial splits. Maximality forces each set with a fixed positive gain to have measure zero. [Mixing](LognormalSimplex/Mixing.lean) then gives a probability on the extreme boundary. [MomentRefinement](LognormalSimplex/MomentRefinement.lean) proves that uniqueness for every solution would force the common refinement of § 2.

**2. Construct three solutions.** If the solution is unique, it is the only extreme point and has a unique representation. For steps 2–4, assume there are at least two distinct solutions.

Write $Y=x-t$. For two distinct parameters $b,c$ and their midpoint $m$, construct finite positive measures $`\nu_i`$ on the given domain such that

```math
\int Y\,d\nu_i=i,\qquad
\int Y^2p\,d\nu_i=L(p),\qquad i\in\{b,c,m\}.
```

Here $p$ runs over all real polynomials. On the half-line, [Resolvent](LognormalSimplex/Resolvent.lean) finds $t\le -1$ where two solutions have different integrals of $1/Y$. On the line, [Evaluation](LognormalSimplex/Evaluation.lean) uses separation by complex resolvents and reflection of polynomial roots to bound point evaluations on an interval. Choosing a nonatom there gives a bound of $L(p^2)$ by a constant times $L((Yp)^2)$. [Extension](LognormalSimplex/Extension.lean) uses these estimates to show that both parameters are admissible. [Quadratic](LognormalSimplex/Quadratic.lean) turns positivity on squares, and on $xp^2$ for the half-line, into existence of a measure.

**3. Minimize the masses.** [Saturation](LognormalSimplex/Saturation.lean) chooses the smallest possible mass $`a_i`$ of each $`\nu_i`$. Dividing $p$ by $Y$ shows that, for fixed $i$, the constraints determine the integral of $Yp$. The second identity below gives a probability solution.

```math
a_i=\sup_p\left(2\int Yp\,d\nu_i-L(p^2)\right),
\qquad d\mu_i=Y^2\,d\nu_i.
```

The gap from the supremum equals the integral of $(Yp-1)^2$ against $`\nu_i`$. [InverseLaws](LognormalSimplex/InverseLaws.lean) and [Approximation](LognormalSimplex/Approximation.lean) give near maximizers $`p_n,q_n`$ for $b,c$ whose averages work for $m$. Put $`Q_n=p_n-q_n`$ and $`H_n=YQ_n`$. Then $`L(Q_n)`$ tends to $b-c$, $`L(H_n)`$ tends to zero and $`L(Q_n^2)`$ stays bounded.

**Comparison with the classical construction.** In the variable $Y$, the zeroth and first moments $`a_i`$ and $i$ precede the prescribed sequence. Integrating the same square gives a lower bound on the mass of every extension on the whole line. Our construction attains it even for the parameters chosen on the half-line.

The translated Hamburger problem is indeterminate in both cases because translation preserves the two distinct original solutions. Let $`P_j`$ be the orthonormal polynomials for the prescribed moments in $Y$. Expand $p$ in this basis, complete the square in each coefficient and take the supremum over all degrees. This gives

```math
r_{ij}=\int Y P_j(Y)\,d\nu_i
=iP_j(0)+L\left(\frac{P_j(Y)-P_j(0)}{Y}\right),\qquad
a_i=\sum_{j\ge0}r_{ij}^2.
```

The quotient is a polynomial. For $`c_{-1}=i`$ the sum equals the bound in [Dyachenko’s preprint, Lemma 12, equation (5)](https://arxiv.org/pdf/1712.00650v1#page=5). The equality case applied to the translated Hamburger problem shows that the resulting $`\mu_i`$ are N-extremal solutions after translation back. This [connection to earlier work](REFERENCES.md#prior6) is a separate observation. Lean neither assumes nor proves N-extremality here.

**4. Force incompatible limits.** Fix the width before taking any limit. The bound on the second moments of the differences gives a single choice that works for every index.

```math
a_m+L(Q_n^2)\le R=a_m+4(2+a_b+a_c),\qquad
\varepsilon=\frac{|b-c|}{2R},\qquad
w=\frac{Y}{Y^2+\varepsilon^2}.
```

The estimate $`|\int w\,d\mu_i-i|\le\varepsilon a_i`$ ensures that $w$ has different means under $`\mu_b`$ and $`\mu_c`$. In [Rational](LognormalSimplex/Rational.lean) we look for two real coefficients $A,d$ in the following family.

```math
v=\frac{1}{Y^2+\varepsilon^2},\qquad
w_m=w,\quad w_b=A w+d v,\quad w_c=-(1+A)w-d v.
```

For multiples of the denominator, the contributions cancel because all three measures have the same polynomial moments. It remains to match the constant and linear terms, as in [Riesz's division argument](REFERENCES.md#balance).

Let $u$ be the difference between the means of $w$ under $`\mu_b`$ and $`\mu_c`$. Denote the corresponding difference for $v$ by $z$. The two equations for $A,d$ have determinant $`u^2+\varepsilon^2 z^2>0`$ since $u\ne 0$. Thus the coefficients are unique in this family. The Lean proof needs only their existence, which `solve_two` establishes. The resulting changes cancel in every polynomial integral.

With $K$ bounding all three absolute values, form the two nonnegative measures and compare their sum with the original split.

```math
u_{\pm}=\sum_{i\in\{m,b,c\}}(K\pm w_i)\mu_i,
\qquad u_{+}+u_{-}=2K\mu_m+2K(\mu_b+\mu_c).
```

[Separation](LognormalSimplex/Separation.lean) constructs tests approaching $`H_n`$ in $`L^1(\mu_m)`$ and zero in $`L^1(\mu_b+\mu_c)`$. In a refinement, the part of $`u_+`$ dominated by $`2K\mu_m`$ would have moments proportional to $L$. Testing this part isolates the middle perturbation and forces the integral of $`wH_n`$ against $`\mu_m`$ to tend to zero, as shown in [Perturbation](LognormalSimplex/Perturbation.lean). But [General](LognormalSimplex/General.lean) proves

```math
\left|L(Q_n)-\int wH_n\,d\mu_m\right|
\le \varepsilon\left(a_m+L(Q_n^2)\right).
```

The right side is at most $|b-c|/2$ for every $n$, while the left side tends to $|b-c|>0$. This contradiction gives a solution with two distinct representations. The segment joining them gives an injection from $[0,1]$.

**5. Check the spaces.** [HalfLine](LognormalSimplex/HalfLine.lean) transfers the result from measures on the line concentrated on $[0,\infty)$ to measures on the half-line itself. [Geometry](LognormalSimplex/Geometry.lean) verifies the convex embedding by bounded continuous test integrals and the equivalence of the two definitions of a mixture. The [formal statements](LognormalSimplex.lean) use the characterization of a Choquet simplex by unique representation given in § 1.

## Troubleshooting and privacy

* If a download fails, check your connection and free disk space, then repeat step 1 in the same directory. Check `lake --version` there to confirm that it uses Lean 4.24.0.
* If the source list differs, check for missing files and extra `.lean` files, including backup copies. To inspect a type mismatch, compare the named theorem with its counterpart in [ExpectedStatements.lean](ExpectedStatements.lean).
* If verification fails, check that the temporary directory exists and is writable. The verifier reports which module it is compiling and suppresses raw compiler output because errors can contain local paths. For more detail, run `lake build LognormalSimplex` locally and then `lake env lean ExpectedStatements.lean`. A successful build alone does not run the kernel replay in step 2.
* The verifier uses the Lean search path and the temporary directory. It has no upload step. Dependency downloads contact external servers. Elan, Git, Lake and the compiler can include local paths in their own diagnostics. Review logs and screenshots before sharing them.

## Reproducibility

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). We tested both editions with a fresh Lean installation in an isolated profile. All nine dependency revisions matched the supplied manifests.

To repeat two failure tests, use separate copies of the edition. In one copy, add an empty `Extra.lean` file next to the verifier. In the other, replace the conclusion and proof of `nieJeSimplex` with `True := (And.intro True.intro (AGK_original c hc)).left`, keeping the parameters and expected statement unchanged. Run step 2 in each copy. The first run should stop before compilation. The second should report a type mismatch for `LognormalSimplex.nieJeSimplex`. Both should exit with code 1.

To test the scope of § 6, use a third copy. In `theorem stieltjes` alone, change `S.Nonempty →` to `S.Nonempty → S.Subsingleton →` and `intro S E R J hn` to `intro S E R J hn _`. Leave `ExpectedStatements.lean` unchanged. The proof still compiles, but it no longer covers multiple solutions. The verifier should reject the type of `LognormalSimplex.stieltjes`.
