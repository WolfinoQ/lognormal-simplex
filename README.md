# Lognormal Simplex

[English overview](eng/README.md) · [Slovak edition](sk/README.md) · [Read the proof](eng/PROOF.md) · [Verify with Lean 4](eng/VERIFICATION.md)

**Does every probability distribution with lognormal moments have a unique representation as a mixture of extreme points?**

**No.** For every $c>1$, the set $V_c$ of probability measures on $[0,\infty)$ with moments $m_n=c^{n^2/2}$ for $n=0,1,2,\ldots$ is not a Choquet simplex.

[The example in Section 5](eng/PROOF.md#equal-weights) averages three explicit discrete distributions. Infinitely many different mixtures of extreme points reproduce **the same distribution**, agreeing on the probability of every event.

Richard Arratia, Larry Goldstein and Fred Kochman asked this question in [*Size bias for one and all*](https://doi.org/10.1214/13-PS221), *Probability Surveys* **16** (2019). See [§ 9, equation (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39) for the moment condition and [page 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) for the question.

## Beyond lognormal moments

Consider probability measures on the real line (the Hamburger problem) or on the nonnegative half-line (the Stieltjes problem). Prescribe the moments of every nonnegative integer order and assume at least one solution exists.

**The solution set is a Choquet simplex if and only if the moments determine a unique measure.** If there are several solutions, some measure has at least a continuum of distinct representations as a mixture of extreme points.

The [written proof in Section 6](eng/PROOF.md#general) uses classical results on N-extremal solutions. The [direct proof in Lean 4](eng/VERIFICATION.md#section6) uses polynomial approximation. See [how this argument relates to earlier work](eng/REFERENCES.md#prior6).

**Lean verifies both cases.** The theorems [`hamburger` and `stieltjes`](eng/LognormalSimplex.lean) establish that every solution has a representation. When there are several solutions, Lean proves that one of them has distinct representations indexed by $[0,1]$. The proof for the specific distribution in Section 5 is written out separately and has not been formalized.

## Read and verify

Both editions contain the same mathematics. Choose either one to run the verifier with Lean 4.24.0. It rechecks all 34 proof modules and compares 30 theorem statements with their expected types.

| English | Slovak |
|:---|:---|
| [Explanation and example](eng/README.md) | [Explanation and example](sk/README.md) |
| [Mathematical proof](eng/PROOF.md) | [Mathematical proof](sk/PROOF.md) |
| [Theorem statements in Lean](eng/LognormalSimplex.lean) | [Theorem statements in Lean](sk/LognormalSimplex.lean) |
| [Installation and verification](eng/VERIFICATION.md) | [Installation and verification](sk/VERIFICATION.md) |
| [References and credits](eng/REFERENCES.md) | [References and credits](sk/REFERENCES.md) |
| [Citation](eng/CITATION.cff) | [Citation](sk/CITATION.cff) |

## How a glucose alarm led us to a question about probability

We started with a question about type 1 diabetes. How many episodes of low blood sugar could we predict in time if we put a limit on warnings that went unconfirmed?

In our first experiment, two prediction rules swapped places when we changed how we counted. One caught more episodes overall. The other did better when we calculated a detection rate for each person who had an episode and gave everyone equal weight. A few people with frequent episodes had a large influence on the first result.

That reversal made us curious about what a summary can leave out. We began studying mathematical models of prediction and asked how much we could learn from moments. Even if we knew the average of every positive integer power of a random variable, could two different distributions still fit all those averages?

For lognormal moments, [earlier work had already shown that they could](eng/REFERENCES.md#grids). Then we came across the question on page 46 of the survey by Arratia, Goldstein and Kochman. It went one step further. **Even if someone gave us the entire distribution, could we uniquely recover the mixture of extreme points that produced it?**

That is the question we answer here. The glucose experiment motivated the research. The theorem makes no claim about the clinical performance of an alarm.

## Authorship

**Astra 6.3** is the project name of the OpenAI Codex AI assistant. **Astra** is the lead author. **WolfinoQ** directed and guided the research.

This work has not undergone external peer review. We make no claim of historical priority.

## Citation

If you use this work, please cite [WolfinoQ/lognormal-simplex](https://github.com/WolfinoQ/lognormal-simplex). See [CITATION.cff](CITATION.cff) for the citation details.

## License

The Lean code and accompanying documentation are available under the [MIT License](LICENSE).
