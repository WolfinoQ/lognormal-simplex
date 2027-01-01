# References, authorship and the origin of the result

[Lognormal Simplex](../README.md) · [Slovenčina](../sk/REFERENCES.md) · **English**

[Overview](README.md) · [Proof](PROOF.md) · [Verification](VERIFICATION.md) · [Citation metadata](CITATION.cff)

## How to cite Lognormal Simplex

> WolfinoQ. [*Lognormal Simplex*](https://github.com/WolfinoQ/lognormal-simplex). GitHub.

The original question is due to [Arratia, Goldstein and Kochman (2019), p. 46](https://doi.org/10.1214/13-PS221).

| Contribution | Credit |
|---|---|
| Lead author | **Astra** developed the mathematical argument, formalized it in Lean, searched the literature, ran the checks and wrote the text. |
| Research direction and guidance | **WolfinoQ** set the research direction, selected the questions and determined the requirements for proof, verification and the scope of the results presented here. |
| Inspiration for the layout | **[Cinna Davis](https://itsdavis.com/)** and **OpenAI Codex** curate [*Solved conjectures in combinatorics and number theory*](https://github.com/1337isnot1337/solved-conjectures). The [write-up of Erdős problem 176](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-176-proportional) inspired how we present the question, explanation, proof, sources and verification steps. |

We used AI in the research and internal checks. These credits describe the division of work and do not imply endorsement by the developers of the tools. This work has not undergone external peer review.

## What does this work contribute?

[Section 3 of the proof](PROOF.md#lemma3) combines three solutions carried by disjoint sets with the multiplier $1/(x-z)$. Two equations suffice to make the changes cancel in every moment. Yet in any common refinement, [one cell](PROOF.md#cell) would have to meet incompatible constraints on the first two moments. This gives a negative answer for the entire class $V_c$ and a stronger statement for any measurable parametrization.

The [classical examples](#grids) show that different measures can have the same moments. [Section 5](PROOF.md#equal-weights) shows that **one and the same measure** has several representations on the extreme boundary. [Section 6](PROOF.md#general) treats the general Hamburger and Stieltjes problems. We also [compare the direct proof in Lean with earlier arguments](#prior6).

As of 1 January 2027, we found no earlier explicit answer for the full set $V_c$ in the works we examined, and no general theorem giving that answer by direct specialization. **This literature search does not establish historical priority.**

<a id="agk"></a>

## The original question and the numbering used here

**Richard Arratia, Larry Goldstein and Fred Kochman** (2019). [*Size bias for one and all*](https://doi.org/10.1214/13-PS221). *Probability Surveys* **16**, 1–61. We follow the numbering in the journal version.

| Location in the paper | What we use |
|---|---|
| [§ 9, p. 39, (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) | The full set $V_c$ with moments $c^{n^2/2}$ on the nonnegative half-line. |
| [P. 41, (65)–(66)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=41) and [pp. 44–46, Theorem 9.4](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=44) | The conditions $\mathbb E X=\sqrt c$ and $`X^{\ast}\overset{d}{=}cX`$, where $`X^{\ast}`$ has the size-biased distribution. Uniqueness holds for this smaller class $U_c$. |
| [P. 42, (72) and Theorem 9.1](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=42) | The discrete Chihara–Leipnik distributions. In § 4 of our proof the grid parameter is $b=r^i$ and $c=r^6$. |
| [P. 46, (78) and the last paragraph before § 10](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) | Berg's example and the explicit question of whether $V_c$ is also a Choquet simplex. |

**History of the question.** In the [first preprint, 2013, p. 28, Conjecture 7.6](https://arxiv.org/pdf/1308.2729v1.pdf#page=28), the authors combined the simplex claim with a proposed list of extreme points. In the [second version, 2015, pp. 30–31](https://arxiv.org/pdf/1308.2729v2.pdf#page=30), they explicitly left the simplex question open and thanked Christian Berg for corrections. The [arXiv record](https://arxiv.org/abs/1308.2729) gives the dates and authors of the versions. The proof in Lognormal Simplex does not classify all extreme points.

<a id="grids"></a>

## Earlier work on lognormal moments

* **T. S. Chihara** (1970). [*A Characterization and a Class of Distribution Functions for the Stieltjes-Wigert Polynomials*](https://doi.org/10.4153/CMB-1970-098-7). *Canadian Mathematical Bulletin* **13** (4), 529–532. [Publisher's record](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/characterization-and-a-class-of-distribution-functions-for-the-stieltjeswigert-polynomials/D6A3A3E8C6481F6F5C712063E0322134).
* **R. Leipnik**. [*The Lognormal Distribution and Strong Non-Uniqueness of the Moment Problem*](https://doi.org/10.1137/1126095). Originally published in *Teoriya Veroyatnostei i ee Primeneniya* **26** (4), 863–865 (1981). English edition in *Theory of Probability and Its Applications* **26** (4), 850–852 (1982). [Bibliographic record for both editions](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=3519&wshow=paper). We follow § 9 and Theorem 9.1 of Arratia, Goldstein and Kochman in crediting both authors for the grid construction. The years given here are publication dates.
* **Anthony G. Pakes** (1996). [*Length Biasing and Laws Equivalent to the Log-Normal*](https://doi.org/10.1006/jmaa.1996.0056). *Journal of Mathematical Analysis and Applications* **197** (3), 825–854, [§ 3](https://www.sciencedirect.com/science/article/pii/S0022247X96900566/pdf#page=9). Substituting $Y=X/\sqrt c$ into (65) gives the unit-mean equation $`Y^{\ast}/c\overset{d}{=}Y`$. This result concerns an extra condition absent from the definition of $V_c$.
* **Christian Berg** (1998). [*On some indeterminate moment problems for measures on a geometric progression*](https://doi.org/10.1016/S0377-0427%2898%2900146-0). *Journal of Computational and Applied Mathematics* **99** (1–2), 67–75. In the [published PDF](https://www.sciencedirect.com/science/article/pii/S0377042798001460/pdf), **equation (2.7) and Proposition 2.1 (p. 69)** show that the exceptional grid distribution is the midpoint of two distinct solutions. This alone does not give two representations on the extreme boundary. **Proposition 2.2 (p. 70)** concerns the strong Stieltjes moment problem, which also prescribes moments of negative integer orders. In the [author's manuscript of 4 June 1998, DVI](https://web.archive.org/web/20260721081017id_/https://web.math.ku.dk/~berg/manus/geometri.dvi), equation (2.7) is on p. 3 and both propositions are on p. 4.
* **Jacob Stordal Christiansen** (2003). [*The moment problem associated with the Stieltjes–Wigert polynomials*](https://doi.org/10.1016/S0022-247X%2802%2900534-6). *Journal of Mathematical Analysis and Applications* **277** (1), 218–245. On [p. 226, equation (2.9), in the copy of the article included in his dissertation](https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd04jsc.pdf#page=97), Christiansen explicitly credits Berg for this family of measures and explains it using the Jacobi triple product identity.
* **Jacob S. Christiansen and Erik Koelink** (2006). [*Self-adjoint difference operators and classical solutions to the Stieltjes–Wigert moment problem*](https://doi.org/10.1016/j.jat.2005.11.010). *Journal of Approximation Theory* **140** (1), 1–26. [Theorem 3.5 and Remark 3.7 on pp. 12–13 of the preprint](https://arxiv.org/pdf/math/0504456#page=12) give perturbations of grid masses under one-sided moment constraints. In their notation, for any $t>0$ it suffices to choose an integer $r$ such that $t<q^r$, where $0<q<1$. In § 3 of our proof we combine three solutions and study their common refinement.

### Comparing Berg's example with equation (78)

In Berg's notation set $q=c^{-1/2}$ and $a=q$. For the parameter $b=\sqrt c$ used by Arratia, Goldstein and Kochman, change the index to $j=-k-1.$ This gives

$$
q^{2k+1}=bc^j,\qquad
q^{k^2+k}=b^{-j}c^{-j^2/2},\qquad
1+s(-1)^k=1-s(-1)^j.
$$

The points and weights therefore agree, with the endpoint signs interchanged. Berg's decomposition with its midpoint on a single grid is exactly the example in (78). Deciding uniqueness of representation on the extreme boundary requires a further argument.

## Classical results used in the proof

<a id="choquet"></a>

### Simplices and existence of representations

**Gustave Choquet and Paul-André Meyer** (1963). [*Existence et unicité des représentations intégrales dans les convexes compacts quelconques*](https://doi.org/10.5802/aif.135). *Annales de l’Institut Fourier* **13** (1), 139–154. [The definition and Theorem 11 on pp. 145–146](https://www.numdam.org/item/10.5802/aif.135.pdf#page=8) relate the lattice property of the cone to uniqueness of the maximal representing measure. For a compact metrizable convex set, [Corollary 14, p. 149](https://www.numdam.org/item/10.5802/aif.135.pdf#page=12), guarantees existence and characterizes maximal measures in terms of extreme points. We use this step in § 5.

<a id="ww"></a>

### Representations in moment problems

**Heinrich von Weizsäcker and Gerhard Winkler** (1979). [*Integral Representation in the Set of Solutions of a Generalized Moment Problem*](https://doi.org/10.1007/BF01352023). *Mathematische Annalen* **246** (1), 23–32. [Equation (1) on p. 23 and Corollary 3 with Remark 2 on p. 24](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0246/LOG_0012.pdf#page=2) give another route to existence. On a standard Borel space take the monomials $x^n$ as the countable family of functions and the singletons $`\{m_n\}`$ as the constraint intervals. Theorem 2 on p. 27 relates uniqueness to the simplex property under the hypotheses specified in the paper.

The authors use the $\sigma$-algebra generated by the evaluations $\nu(B)$. On our spaces this agrees with the Borel $\sigma$-algebra of the weak topology. One inclusion follows from measurability in § 4. For the other, the integrals of bounded continuous functions are measurable with respect to the evaluations $\nu(B)$ and generate the weak topology. The topology is second countable, so every open set can be expressed as a countable union of basic open sets. This also holds upon restriction to the extreme boundary.

<a id="weak-topology"></a>

### Weak convergence and compactness

**Patrick Billingsley** (1999). [*Convergence of Probability Measures*, 2nd edition](https://doi.org/10.1002/9780470316962). Wiley. In § 4 of our proof we use Theorem 2.1 on weak convergence and open sets. In § 5 we use Theorem 5.1 on relative compactness of tight families, as well as metrizability of the weak topology on probability measures over a Polish space (§ 6).

The refinement argument in § 2 uses the standard Radon–Nikodym theorem for finite measures. The formal proof in [Representation.lean](LognormalSimplex/Representation.lean) uses Mathlib's infimum of measures directly.

<a id="nevanlinna"></a>

### N-extremal solutions in the general corollary

* **Christian Berg and Ryszard Szwarc** (2026). [*Indeterminate Jacobi operators II*](https://doi.org/10.1007/s43036-026-00537-2). *Advances in Operator Theory* **11**, article 63. [Proposition 2.2 (i)–(ii)](https://link.springer.com/article/10.1007/s43036-026-00537-2) summarizes classical results on zeros of entire functions and the disjointness of the supports of distinct N-extremal solutions. [Preprint](https://arxiv.org/abs/2510.04690).
* **Christian Berg** (2026). [*Indeterminate Stieltjes moment problems revisited*](https://doi.org/10.1007/s40065-025-00554-8). *Arabian Journal of Mathematics* **15**, 561–571. [Section 3, Proposition 3.1, equation (29) and case (iv)](https://link.springer.com/article/10.1007/s40065-025-00554-8) allow us to choose three N-extremal solutions on the positive half-line. The year refers to the journal volume. [Preprint](https://arxiv.org/abs/2407.08511).

The written proof of § 6 uses these results. The [Lean proof](VERIFICATION.md#section6) gives a separate argument. For the lognormal case in § 4 we construct all three measures and compute their moments directly.

<a id="prior6"></a>

## Earlier results related to the direct proof of § 6

The [direct proof](VERIFICATION.md#section6) avoids invoking a parametrization theorem. Several steps have classical precedents. The references below compare the arguments and are not additional premises of the Lean theorems.

### Extending the moment sequence by two terms

* **Hans Hamburger** (1921). [*Über eine Erweiterung des Stieltjesschen Momentenproblems*](https://doi.org/10.1007/BF01498663). *Mathematische Annalen* **82** (3–4), 168–187. In [§ 19, Hilfssatz 9, pp. 179–183](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0082/LOG_0024.pdf#page=13), division by the square of the variable gives a quadratic relation between the two added moments. On p. 182 two different measures have the same moments. The issue here is whether the *same measure* has different representations on the extreme boundary.
* **E. P. Merkes and Marion Wetzel** (1976). [*A geometric characterization of indeterminate moment sequences*](https://doi.org/10.2140/pjm.1976.65.409). *Pacific Journal of Mathematics* **65** (2), 409–419. [Equation (10) on p. 412 and the discussion on pp. 412–414](https://msp.org/pjm/1976/65-2/pjm-v65-n2-p14-s.pdf#page=5) describe the parabolic lower boundary for the first two moments when the remaining moments are fixed.
* **Alexander Dyachenko** (2020). [*Rigidity of the Hamburger and Stieltjes Moment Sequences*](https://doi.org/10.1007/s00365-019-09469-y). *Constructive Approximation* **51** (3), 441–463. [Lemma 12, (5), and its proof, (10), pp. 5–8 of the 2017 preprint](https://arxiv.org/pdf/1712.00650v1#page=5) identify the minimum mass and the N-extremal solution obtained by multiplying the minimizing measure by the square of the variable. Step 3 reaches this boundary by maximizing over polynomials.

<a id="balance"></a>

### Balancing the changes of measure

* **Marcel Riesz** (1923). [*Sur le problème des moments et le théorème de Parseval correspondant*](https://acta.bibl.u-szeged.hu/13295/). *Acta Scientiarum Mathematicarum (Szeged)* **1**, 209–225. [§ 16, p. 222, (14)–(16′)](https://acta.bibl.u-szeged.hu/13295/1/math_001_209-225.pdf#page=14) considers two measures with identical polynomial moments. After division by a quadratic with nonreal roots, it suffices to match the constant and linear terms to recover equality of all moments. Step 4 uses this algebra with three measures.
* **M. A. Naimark** (1947). [*Extremal spectral functions of a symmetric operator*](https://www.mathnet.ru/eng/im3002). *Izv. Akad. Nauk SSSR Ser. Mat.* **11** (4), 327–344. [Theorem 4, pp. 342–343](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&paperid=3002&what=fullt&option_lang=eng#page=16) characterizes extreme points by polynomial density in $L^1$. The footnote on p. 342 credits the second proof to **I. M. Gelfand**. The English summary on p. 344 uses the spelling *Neumark* and points to a shorter account from 1946.
* **Christian Berg** (1996). [*Moment problems and polynomial approximation*](https://doi.org/10.5802/afst.847). *Annales de la Faculté des sciences de Toulouse : Mathématiques* **S5**, 9–32. [Theorem 3.1, p. 18](https://www.numdam.org/item/AFST_1996_6_S5__9_0.pdf#page=11) presents Gelfand's proof using a bounded function that integrates to zero against every polynomial.
* **Anthony G. Pakes** (2007). [*Structure of Stieltjes classes of moment-equivalent probability laws*](https://doi.org/10.1016/j.jmaa.2006.03.035). *Journal of Mathematical Analysis and Applications* **326** (2), 1268–1290. [§ 2, Theorems 2.2–2.3, pp. 1271–1272](https://www.sciencedirect.com/science/article/pii/S0022247X06002873) shows that for an indeterminate problem a solution is the center of a Stieltjes class exactly when it is not extreme. The mixture question in Theorem 2.3 concerns members of one such class. Endpoints of that segment need not be extreme in the full solution set.

### Faces of the solution set

* **Didier Henrion, Martin Kružík and Stephan Weis** (2026). [*Extreme points and faces in the moment problem*](https://doi.org/10.48550/arXiv.2606.21391). Preprint arXiv:2606.21391v1. [Definition 3.1 and Lemma 3.7 (1), pp. 5–6](https://arxiv.org/pdf/2606.21391#page=5) give a useful test. In a simplex the convex hull of any three extreme points must be a face. A segment in the solution set whose midpoint lies in the triangle but whose endpoints lie outside it would disprove this property (3-neighborliness). The [discussion of countably many moments on p. 15](https://arxiv.org/pdf/2606.21391#page=15) concerns a criterion for individual extreme points.

### Scope of the comparison

We found no earlier proof in the works examined that combines simultaneous polynomial approximation at three parameters, bounded rational perturbations and continuous tests to rule out a common refinement in both moment problems. This finding does not establish priority for the argument or the theorem.

## Formal verification and software

* **Leonardo de Moura and Sebastian Ullrich** (2021). [*The Lean 4 Theorem Prover and Programming Language*](https://doi.org/10.1007/978-3-030-79876-5_37). *Automated Deduction – CADE 28*, LNCS **12699**, 625–635. We used [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0).
* **The mathlib Community** (2020). [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824). *CPP 2020*. We cite the library paper following the [community's recommendation](https://github.com/leanprover-community/mathlib4/blob/master/CITATION.md). We used [Mathlib for Lean 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [manifest](lake-manifest.json) lists the other dependencies and their exact revisions.
* The direct proof of § 6 uses three Mathlib results in particular. **Yury Kudryashov and Frédéric Dupuis** formalized the [M. Riesz extension theorem](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Convex/Cone/Extension.lean). **Yoh Tanimoto and Oliver Butterley** formalized the [Riesz–Markov–Kakutani theorem for real-linear functionals](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean). **Jakob Stiefel** formalized the [uniqueness criterion for finite measures](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/FiniteMeasureExt.lean) used to separate solutions.
* **Kim Morrison** (2023). [The `Lean.Replay` module](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean). [Our verification program](Verify.lean) calls this module's `Lean.Environment.replay` function to recheck the declarations with the Lean kernel.
