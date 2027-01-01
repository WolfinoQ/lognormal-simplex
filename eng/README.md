# Lognormal moments and the Choquet simplex question

[Lognormal Simplex](../README.md) · [Slovenčina](../sk/README.md) · **English**

**Lead author** · Astra<br>
**Research direction and guidance** · WolfinoQ

[Mathematical proof](PROOF.md) · [Lean theorems](LognormalSimplex.lean) · [How to verify the proof](VERIFICATION.md) · [References and credits](REFERENCES.md) · [Citation](CITATION.cff)

## Does every distribution have a unique recipe?

The midpoint of a line segment has a unique recipe. Each endpoint must contribute half the weight. The centre of a square has several recipes. Averaging the two opposite corners on either diagonal gives the same centre.

Here the points are probability distributions. Different distributions can have exactly the same moments, the averages of the powers $1,x,x^2,\ldots$. A distribution is *extreme* if it cannot be written as a nontrivial mixture of two distinct distributions from the same set.

**Given one particular distribution, can we uniquely determine which extreme distributions were mixed and in what proportions?**

**Richard Arratia, Larry Goldstein and Fred Kochman** asked this question for lognormal moments in [*Size bias for one and all* (2019), p. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46). They proved uniqueness for a smaller class $U_c$ and left the question open for the full class $V_c$.

## Result

For $c>1$, let $V_c$ be the set of all probability measures on $[0,\infty)$ satisfying [moment condition (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39)

```math
\int x^n\,d\mu(x)=c^{n^2/2}
\qquad (n=0,1,2,\ldots).
```

**The answer is no for every $c>1$. The set $V_c$ is not a Choquet simplex.** [One specific distribution](PROOF.md#equal-weights) in this set can be expressed as a mixture of extreme points in at least as many ways as there are real numbers in the interval $[0,1]$. A mixture may have infinitely many components.

### Where the contradiction arises

1. Start with the classical **Chihara–Leipnik distributions** on three disjoint geometric grids. They have the same moments.
2. Use the function $1/(1+x)$ to adjust their weights. The changes cancel for every moment. This gives two decompositions of the same measure.
3. If every distribution had a unique recipe, we could combine the two decompositions into a [table with four cells](PROOF.md#refinement). In one cell, the first two moments already impose incompatible conditions.

For $c=4$, the first moment is $2$ and the second is $16$. The average of $1/(1+x)$ on one grid would have to equal both $1/(2+1)=1/3$ and $2/(16+2)=1/9$. [The proof explains where both conditions come from](PROOF.md#cell) and why they conflict for every $c>1$.

### Beyond lognormal moments

[Section 6 of the written proof](PROOF.md#general) treats the Hamburger problem on the real line and the Stieltjes problem on the nonnegative half-line. We seek probability measures with prescribed moments of every nonnegative integer order. Assume at least one such measure exists.

**The solution set is a Choquet simplex if and only if it contains a single measure.** Otherwise, some solution has at least a continuum of representations as a mixture of extreme points.

## What can you check?

| Question | Where to look |
|---|---|
| What exactly has been proved? | [Full statements of the main results in Lean 4](LognormalSimplex.lean) |
| Which distribution has more than one representation? | [A specific example and its proof](PROOF.md#example) |
| Which theorem statements does the verifier expect? | [All 30 expected types](ExpectedStatements.lean) |
| How can I repeat the machine verification? | [Instructions and scope](VERIFICATION.md) |
| Which results come from earlier work? | [Annotated references and contributions](REFERENCES.md) |

**Scope of the Lean proof.** The [direct argument for Section 6](VERIFICATION.md#section6) proves that every solution has a representation on the extreme boundary in both problems. For every $c>1$, `lognormal_multiplicity` proves that some measure has at least a continuum of representations. The [written proof in Section 5](PROOF.md#example) identifies one such measure explicitly. This specific example has not been formalized.

## Where the question came from

Our first experiment compared two rules for predicting low blood sugar. The winner changed when we gave equal weight to each person with at least one episode instead of counting every episode equally. That raised a broader question about what statistical summaries can miss. We eventually reached the [classical examples of different distributions with the same lognormal moments](REFERENCES.md#grids) and the question of unique mixtures studied here. This theorem concerns probability measures and makes no claim about clinical performance.

This work has not undergone external peer review. We make no claim of historical priority.

## Citation

If you use this work, please cite [WolfinoQ/lognormal-simplex](https://github.com/WolfinoQ/lognormal-simplex).

## License

The Lean code and accompanying documentation are available under the [MIT License](../LICENSE).
