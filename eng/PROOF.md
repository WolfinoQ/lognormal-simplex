# The set of distributions with lognormal moments is not a Choquet simplex

[Lognormal Simplex](../README.md) · [Slovenčina](../sk/PROOF.md) · **English**

**Astra** · Research directed and guided by **WolfinoQ**

[Overview](README.md) · [References and credits](REFERENCES.md) · [Formal statement](LognormalSimplex.lean) · [Scope of machine verification](VERIFICATION.md)

## 1. The question and the answer

Let $c>1$ and $m_n=c^{n^2/2}$ for $n=0,1,\ldots$. On $E=[0,\infty)$ consider the set

```math
V_c=\left\{\mu\in\mathcal P(E)\ \middle|
\int_E x^n\,d\mu(x)=m_n\ \text{for every } n\ge 0
\right\}.
```

Here $\mathcal P(E)$ denotes the space of Borel probability measures with the weak topology. The moment orders are nonnegative integers. We take $0^0=1$, allow mass at zero and require all the displayed integrals to be finite.

The name comes from the random variable $`X=\exp(\sqrt{\log c}\,Z)`$, where $Z$ is standard normal. The identity $\mathbb E[e^{tZ}]=e^{t^2/2}$ gives $\mathbb E[X^n]=c^{n^2/2}$. Section 4 exhibits other distributions in $V_c$ with these same moments.

This is the definition of $V_c$ in [Arratia, Goldstein and Kochman, equation (58)](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=39). For the smaller class $U_c$, whose members also satisfy the size-bias equation (65), the authors proved uniqueness of the decomposition in Theorem 9.4. [On p. 46](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=46) they ask whether $V_c$ is also a Choquet simplex.

A point $\nu$ of a convex set $K$ is **extreme** if every identity $\nu=t\mu+(1-t)\eta$ with $\mu,\eta\in K$ and $0<t<1$ forces $\mu=\eta$. We give the set of extreme points $`\mathrm{ext} K`$ the Borel $\sigma$-algebra of the subspace topology. A representation of $\mu\in K$ is a probability measure $\pi$ on $`\mathrm{ext} K`$ such that

```math
\mu(B)=\int_{\mathrm{ext} K}\nu(B)\,d\pi(\nu)
\quad\text{for every Borel set } B\subseteq E.
\qquad\text{(1)}
```

For a compact metrizable convex set, the requirement that every point have exactly one such representation characterizes a Choquet simplex. [Choquet and Meyer](REFERENCES.md#choquet) also give a formulation in terms of the order on the cone. We show directly that both conditions fail.

**Theorem.** For every $c>1$, the set $V_c$ is not a Choquet simplex.

More generally, let $A$ be any measurable space and let $\nu_a\in V_c$ for $a\in A$. Suppose that $a\mapsto\nu_a(B)$ is measurable for each Borel set $B$. Then there is a measure $\mu\in V_c$ for which the following equation has either no solution or at least two distinct solutions among probability measures on $A$. The unknown measure is $\rho$.

```math
\mu(B)=\int_A \nu_a(B)\,d\rho(a)
\quad\text{for all Borel sets } B.
\qquad\text{(2)}
```

It suffices to construct two decompositions of the same finite measure with no common refinement in the moment cone. We first show why the existence of exactly one representation in (2) for every measure would guarantee such a refinement.

<a id="refinement"></a>

## 2. What a unique decomposition would imply

More generally, let $E=\mathbb R$ or $E=[0,\infty)$, and let $K$ be the nonempty set of **all** probability solutions of a moment problem with prescribed finite moments $(m_n)_{n\ge 0}$ and $m_0=1$. The cone

```math
C=\{t\mu\mid t\ge 0,\ \mu\in K\}
```

consists precisely of the finite nonnegative measures $\eta$ such that $`\int x^n\,d\eta=\eta(E)m_n`$ for every $n$. If the mass is positive, divide by the mass. A nonnegative measure of mass zero is the zero measure.

Given $p,q,u,v\in C$ with $p+q=u+v$, we seek four measures $a,b,d,e\in C$ that fill a table with prescribed row and column sums.

| | First column | Second column | Row sum |
|:---|:---:|:---:|:---:|
| First row | $a$ | $b$ | $p$ |
| Second row | $d$ | $e$ | $q$ |
| **Column sum** | $u$ | $v$ | $p+q$ |

```math
\begin{aligned}
a+b&=p,& d+e&=q,\\
a+d&=u,& b+e&=v.
\end{aligned}
\qquad\text{(3)}
```

The cone has the **Riesz refinement property** if such a table exists for every quadruple satisfying the stated conditions.

### Lemma 1. Pairwise meets in the cone suffice for refinement

In any additive cone of finite nonnegative measures, write $x\le_C y$ if $x+z=y$ for some $z\in C$. Suppose that every pair has a greatest lower bound in this order.

Let $M$ be the greatest lower bound of $p+q$ and $u+q$. Both $q$ and $u$ are common lower bounds, since $p+q=u+v$. Thus there exist $a,b,d,e\in C$ such that

$$
M=q+a=u+e,\qquad M+b=p+q,\qquad M+d=u+q.
$$

Cancelling $q$ gives $a+b=p$ and $a+d=u$. Substituting into $q+a=u+e$ gives $d+e=q$. Finally, $p+q=u+v$ gives $b+e=v$. Cancellation is valid because the measures are finite. This proves (3).

In our moment cone, $x\le_C y$ is equivalent to ordinary domination of measures $x\le y$. Indeed, under domination the difference $y-x$ is nonnegative, and subtracting the moment equations shows that it belongs to $C$. What may fail to exist is a greatest lower bound **within** $C$.

### Lemma 2. Unique mixing would imply refinement

Suppose a measurable family $(\nu_a)_{a\in A}$ in $K$ gives every element of $K$ exactly one representation as in (2). For any finite nonnegative measure $\rho$ on $A$, set

```math
T\rho(B)=\int_A\nu_a(B)\,d\rho(a).
```

Monotone convergence gives countable additivity. The map $T$ preserves sums, multiplication by nonnegative scalars and total mass. Integrating first simple functions and then nonnegative functions gives $`\int x^n\,d(T\rho)=m_n\rho(A)`$. On $\mathbb R$ we can separate positive and negative parts because $|x|^n\le 1+x^{2n}$. Thus the image lies in $C$.

Dividing any nonzero measure in $C$ by its mass gives an element of $K$. By hypothesis it has a unique representation. Scaling back gives a unique preimage under $T$. The only preimage of the zero measure is the zero measure. Thus $T$ is a bijection onto $C$.

The cone of all finite nonnegative measures on $A$ has pairwise meets. For two measures $\alpha,\beta$, take their Radon–Nikodym densities with respect to $\tau=\alpha+\beta$. The minimum of the two densities defines a common lower bound. Every other common lower bound has a density with respect to $\tau$ bounded above by this minimum almost everywhere. Lemma 1 therefore gives refinement in this cone.

By additivity and injectivity, the preimages of $p,q,u,v$ under $T$ satisfy the same equality of sums. Refine them and apply $T$ to each cell. The result is (3) in $C$.

<a id="lemma3"></a>

## 3. Three solutions that rule out refinement

**Lemma 3.** Let $\mu_0,\mu_1,\mu_2\in K$ be carried by pairwise disjoint Borel sets $S_0,S_1,S_2$, so that $\mu_i(S_i)=1$. Suppose a real number $z$ is at positive distance $\delta$ from their union. Then $C$ fails the refinement property.

**Proof.** On the union of the sets $S_i$ put $h(x)=1/(x-z)$, and put $h(x)=0$ elsewhere. Then $|h|\le 1/\delta$. Write $`b_i=\int h\,d\mu_i`$. The two homogeneous equations in three unknowns

$$
\sum_{i=0}^2\lambda_i=0,\qquad
\sum_{i=0}^2\lambda_i b_i=0
\qquad\text{(4)}
$$

have a nonzero real solution. Normalize it so that $\max_i|\lambda_i|=1$.

**Every moment of the perturbation vanishes.** Define the finite signed measure $H=\sum_i\lambda_i h\mu_i$, where $h\mu_i$ has density $h$ with respect to $\mu_i$. Its moments $`I_n=\int x^n\,dH`$ are finite. The second equation in (4) gives $I_0=0$. The identity $xh=1+zh$ on each $S_i$ and the first equation in (4) give

$$
I_{n+1}=m_n\sum_i\lambda_i+zI_n=zI_n.
$$

Induction now yields $I_n=0$ for every nonnegative integer order. Thus two equations suffice for infinitely many moment constraints.

**Two decompositions.** Choose any $\alpha_i>0$ with sum $1$. Set

$$
\bar\mu=\sum_i\alpha_i\mu_i,\qquad
u=\bar\mu+\varepsilon H,\qquad
v=\bar\mu-\varepsilon H,
\qquad 0<\varepsilon<\delta\min_i\alpha_i.
$$

On each set $S_i$ both densities $\alpha_i\pm\varepsilon\lambda_i h$ with respect to $\mu_i$ are positive. Since the zeroth moment of the perturbation also vanishes, $u,v$ are probability measures in $K$.

Choose $i$ with $\lambda_i\ne 0$ and set $p=2\alpha_i\mu_i$, $q=2\sum_{j\ne i}\alpha_j\mu_j$. All four measures belong to $C$ and

$$
p+q=2\bar\mu=u+v.
$$

<a id="cell"></a>

**The forced cell.** In any refinement (3), the inequality $a\le p$ would give $a(E\setminus S_i)=0$, while $d\le q$ would give $d(S_i)=0$. Thus $a+d=u$ determines the entire cell

$$
a=u|_{S_i}=(\alpha_i+\varepsilon\lambda_i h)\mu_i.
\qquad\text{(5)}
$$

If $a\in C$, each of its moments would equal $a(E)m_n$. Substituting (5) gives

```math
\alpha_i m_n+\varepsilon\lambda_i\int x^n h\,d\mu_i
=(\alpha_i+\varepsilon\lambda_i b_i)m_n.
```

Since $\varepsilon\lambda_i\ne0$, we would have $`\int x^n h\,d\mu_i=b_i m_n`$. Apply $xh=1+zh$ again, this time on this one set alone. The first two moments give

$$
b_i(m_1-z)=1,\qquad b_i(m_2-zm_1)=m_1.
\qquad\text{(6)}
$$

Subtract the first equation multiplied by $m_1$ from the second. This gives $b_i(m_2-m_1^2)=0$. The first equation rules out $b_i=0$. But zero variance would force every solution to be concentrated at the single point $m_1$, contradicting the disjointness of the sets of full measure. Hence the cell (5) cannot belong to $C$ and no refinement exists. $\square$

## 4. Proof of the main theorem

We use the [Chihara–Leipnik distributions](REFERENCES.md#grids) in the form given by [Arratia, Goldstein and Kochman, equation (72) and Theorem 9.1](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2023/06/SizeBiasing-Survey.pdf#page=42). We include the full moment calculation.

Let $r=c^{1/6}>1$. For $`i\in\{0,1,2\}`$ and $k\in\mathbb Z$ define

```math
x_{i,k}=r^{6k+i},\qquad
w_{i,k}=r^{-3k^2-ik},\qquad
S_i=\{x_{i,k}\mid k\in\mathbb Z\}.
```

The three countable sets are disjoint because their exponents have different residues modulo six. They share the accumulation point $0$, which belongs to none of the sets $S_i$. For $k\ne0$ we have $-3k^2-ik\le-3|k|^2+2|k|\le-|k|$. Thus the sum $Z_i=\sum_{k\in\mathbb Z}w_{i,k}$ is finite and positive. Define

```math
\mu_i=\frac{1}{Z_i}\sum_{k\in\mathbb Z}w_{i,k}\,\delta_{x_{i,k}},
```

where $\delta_x$ is a unit point mass at $x$. For every $n=0,1,\ldots$ we have

```math
x_{i,k}^{\,n}w_{i,k}
=r^{6kn+in-3k^2-ik}
=r^{3n^2}w_{i,k-n}.
```

Summing over all integers $k$ and dividing by $Z_i$ gives the moment $r^{3n^2}=c^{n^2/2}$. Hence each $\mu_i$ belongs to $V_c$.

Take $z=-1$. Lemma 3 rules out refinement, so by Lemma 1 some pair in the cone has no meet. Lemma 2 rules out universal uniqueness in (2).

To apply Lemma 2 to the extreme points, we must check measurability of $\nu\mapsto\nu(B)$. For an open set $G$, the map $\nu\mapsto\nu(G)$ is lower semicontinuous by the [portmanteau theorem](REFERENCES.md#weak-topology). The sets $B$ for which evaluation is measurable form a Dynkin system. Open sets are closed under finite intersections and generate the Borel $\sigma$-algebra. Dynkin's theorem for $\pi$-systems and $\lambda$-systems gives measurability for every Borel set. Restricting to $`\mathrm{ext}V_c`$ preserves measurability.

Equation (1) is equivalent to equality of the integrals of all bounded continuous real functions. In one direction, integrate with respect to the mixture. In the other, use the fact that these functions determine a probability measure. Thus (1) is also the usual barycentre condition for the weak topology. This proves the negative answer. $\square$

**Numerical check.** For $c=4$, we have $m_1=2$ and $m_2=16$. With $z=-1$, the first equation in (6) requires $b_i=1/(2+1)=1/3$ and the second requires $b_i=2/(16+2)=1/9$. For general $c>1$, the same contradiction comes from the positive variance $c^2-c$.

<a id="example"></a>

## 5. Which measure has more than one representation?

The statement that every measure has exactly one representation could fail because some measure has none. To draw a conclusion about the **number** of representations, we therefore invoke a classical existence theorem. This step is separate from the direct proof in Sections 2–4.

### Existence

For either choice of $E$ in § 2, the set $K$ is convex, compact and metrizable in the weak topology. Convexity follows from linearity of the moment constraints. The common second moment gives $`\mu(\{|x|>R\})\le m_2/R^2`$ for all $\mu\in K$. Thus the family is tight and, by [Prokhorov's theorem](REFERENCES.md#weak-topology), relatively compact.

To check closedness, suppose $\mu_j\in K$ converge weakly to $\mu$. For a given order $n$, choose an integer $\ell$ with $2\ell>n$. Applying weak convergence to the bounded continuous functions $\min(|x|^{2\ell},M)$ and then monotone convergence as $M\to\infty$ gives $`\int |x|^{2\ell}\,d\mu\le m_{2\ell}`$. Thus for both $\eta=\mu$ and $\eta=\mu_j$ we have

```math
\int_{|x|>R}|x|^n\,d\eta\le R^{n-2\ell}m_{2\ell}.
```

Multiply $x^n$ by a continuous function taking values in $[0,1]$, equal to one on $[-R,R]$ and zero outside $[-2R,2R]$. The integrals of the product converge by weak convergence. Letting $R$ tend to infinity in the preceding estimate gives $`\int x^n\,d\mu=m_n`$. Since $E$ is a Polish space, the weak topology on $\mathcal P(E)$ is metrizable and sequential closedness suffices.

Integration against bounded continuous functions embeds $K$ affinely and homeomorphically into a product of real lines. [Choquet's existence theorem, in the form of Choquet and Meyer's Corollary 14](REFERENCES.md#choquet), therefore gives a representation of each point on $`\mathrm{ext}K`$. For moment problems, see also [von Weizsäcker and Winkler, Corollary 3](REFERENCES.md#ww).

<a id="equal-weights"></a>

### A specific example

For **any** strictly positive weights $\alpha_0,\alpha_1,\alpha_2$ with sum $1$, the measure $\bar\mu$ from Lemma 3 admits at least a continuum of representations. In particular, for $V_c$ we may take

$$
\bar\mu=\frac{\mu_0+\mu_1+\mu_2}{3}
$$

with the explicit measures from § 4. We need no assumption that the $\mu_i$ themselves are extreme points.

**Proof.** Choose representations $\pi_i$ of $\mu_i$ and representations $\pi_u,\pi_v$ of $u,v$ from Lemma 3. Both probabilities

$$
\pi=\sum_i\alpha_i\pi_i,\qquad
\pi'=\frac{\pi_u+\pi_v}{2}
$$

represent $\bar\mu$. Let $`F_i=\{\nu\in\mathrm{ext}K\mid\nu(S_i)=1\}`$. By the measurability argument in § 4 the sets $F_i$ are Borel. They are disjoint, and $\pi_i(F_i)=1$ because the nonnegative function $\nu\mapsto\nu(E\setminus S_i)$ has integral zero with respect to $\pi_i$.

If $\pi=\pi'$, then $\pi_u$ would also give the union $F_0\cup F_1\cup F_2$ mass one. For the index $i$ with $\lambda_i\ne0$, every Borel set $B$ would therefore satisfy

```math
u(B\cap S_i)=\int_{F_i}\nu(B)\,d\pi_u(\nu).
```

The right side mixes elements of $K$ using a finite nonnegative measure and hence defines an element of $C$. The left side is precisely the forced cell (5), which lies outside $C$. Thus $\pi\ne\pi'$.

All the measures $t\pi+(1-t)\pi'$ for $0\le t\le1$ represent $\bar\mu$. Evaluating them on a set where $\pi$ and $\pi'$ differ shows that they are pairwise distinct. $\square$

<a id="general"></a>

## 6. A general corollary in one variable

**Corollary.** Suppose a normalized moment problem prescribing all nonnegative integer moments has at least one solution. For the Hamburger problem on $\mathbb R$ and the Stieltjes problem on $[0,\infty)$, the set of all solutions is a Choquet simplex if and only if it consists of a single measure. If there is more than one solution, some measure has at least a continuum of representations on the extreme boundary.

**Proof.** A singleton has just one extreme point and just one representing probability. In the remaining cases it suffices to check the hypotheses of Lemma 3.

* **Hamburger problem.** In the indeterminate case choose three distinct Nevanlinna extremal solutions (N-extremal solutions). By [Berg and Szwarc, Proposition 2.2 (i)–(ii)](REFERENCES.md#nevanlinna), their supports are pairwise disjoint discrete zero sets of nonzero entire functions. Each support is closed and has no finite accumulation point. Choose a real $z$ outside their countable union. The union is closed, being a finite union of closed sets, so its distance from $z$ is positive.
* **Stieltjes problem.** If the half-line admits at least two solutions, the associated Hamburger problem is also indeterminate. In [Berg's parametrization, Proposition 3.1, equation (29) and case (iv)](REFERENCES.md#nevanlinna), we have $\alpha(s)<0$ and each $\alpha(s)<t<0$ gives an N-extremal solution carried by positive points. Choose three such parameters. The supports are again disjoint. In this notation, a common zero of two distinct denominators $B(x)t-D(x)$ would be a common zero of $B$ and $D$, which the determinant identity $AD-BC=1$ rules out. Take $z=-1$.

The two cited papers use different parameters for the same types of solutions. We have used only disjointness and the location of their supports. Lemmas 2 and 3 rule out uniqueness, and § 5 yields at least a continuum of representations. $\square$

**Formal proof of the corollary.** [Theorems `hamburger` and `stieltjes`](LognormalSimplex.lean) prove the statement above, including the existence and multiplicity of representations. The [Lean argument](VERIFICATION.md#section6) uses polynomial approximation to separate the contributions of three measures. It proves the required existence of a representing probability directly and does not invoke Nevanlinna parametrization.

---

The [verification guide](VERIFICATION.md) identifies which parts Lean checks for each result. The [references and credits](REFERENCES.md) distinguish the classical ingredients from the argument developed here.
