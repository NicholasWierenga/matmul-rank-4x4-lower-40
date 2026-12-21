# Proof guide for the bound of 40

The theorem [`MatrixRankCertificate.exactLower40`](Rank40Solution.lean) rules out **every** exact complex decomposition with fewer than 40 terms. It places no restrictions on the ranks, supports, symmetries or fields of definition of individual coefficient arrays. It does not address border rank. The proof uses no numerical search or numerical certificate.

## Reading the formal statement

[StatementCheck.lean](StatementCheck.lean) imports just the [reference statement](LeapsInBounds/Statements/MatMulRank.lean) and proves the equivalence by `Iff.rfl`. [AsStated.lean](AsStated.lean) applies the proof directly to that statement. The most useful entry points in the proof are [RankForty.lean](RankForty.lean) and [ReductionForty.lean](ReductionForty.lean).

1. [RankBridge40.lean](RankBridge40.lean) expands the two traces in a bilinear formula. Commuting finite sums puts the sum over terms on the inside. The 4,096 coefficient identities leave exactly the entries of the product, in MMRank's convention for the order of multiplication. The argument allows zero terms.
2. [ScalarForty.lean](ScalarForty.lean) extends scalars from ℂ into the algebraic closure of a rational function field in variables indexed by subsets of ℕ. This gives an uncountable algebraically closed field of characteristic zero with enough freedom to use algebraic derivations. A formula over ℂ would remain a formula there. The normalization lemma reduces the target to excluding length 39 with nonzero terms. This implication covers every shorter formula as well.
3. [Bound33.lean](Bound33.lean) supplies the rectangular lower bound of 33 for the format ⟨3,4,4⟩. The square argument uses it to restrict which collections of terms can survive a projection. [Rank39.lean](Rank39.lean) also provides the earlier square bound of 39. The new proof in [RankForty.lean](RankForty.lean) discharges the length-39 exclusion itself.

## The spaces that organize the proof

Work over the extended field $K$. Index the terms by a set $I$ of size 39. The three coefficient lists are linear maps $α,β,γ$ from matrix spaces to $K^I$. The product $XY$ of two subspaces of $K^I$ is the span of coordinatewise products. For subspaces $L$ and $X$ define the conductor

$$
(L:X) = \{z \in K^I : xz \in L \text{ for all }x \in X\}.
$$

Choose a generic column $η$ and put $m(u)=α(ηu)$ for row vectors $u$. Rescale terms without changing the tensor. Let $M_*$ be the image of all four row directions, and let $M$ be the image of the hyperplane $\ker f$ for a generic covector $f$. Write $B_0$ for the lists $β(B)$ with $Bη=0$, and $N$ for the image of $γ$. Then

$$
D=(N:M),\qquad Z=(B_0:M),\qquad Z_*=(B_0:M_*).
$$

The main integer parameters are $z=\dim Z$ and $z_*=\dim Z_*$. Restricting the row arguments enlarges the conductor, so $z_*\le z$. The multiplication identities constrain both conductors at once. For example, the absence of zero divisors on the relevant spaces gives lower bounds on dimensions of products, while inclusion in $B_0$ supplies an upper bound of 12.

[DataOnOpen40.lean](DataOnOpen40.lean) and [Setup39.lean](Setup39.lean) organize the simultaneous choices. Genericity is proved by intersecting nonempty open conditions. [Differentials40.lean](Differentials40.lean) gives derivations that prescribe the motion of a generic point while killing any required finite set of coefficients. These are algebraic derivations over ℚ.

## Exhausting the possible dimensions

[ReductionForty.lean](ReductionForty.lean) connects the following reductions. It first obtains a uniform bound for every admissible normalization. It then applies that bound to cyclic rotations of the algorithm before choosing a common generic point for the small dimensions. This order matters because a choice good for just one rotation would not give the required chart conditions.

| Case | Where the proof closes |
| --- | --- |
| $z\ge5$ | [AtMostSix39](AtMostSix39.lean), [AtMostFive40](AtMostFive40.lean) and [AtMostFour40](AtMostFour40.lean) use the dual dimensions and the costs of passing from projected to full words to prove $z\le4$. |
| $z=4$ | [FullFour40](FullFour40.lean) forces $z_*=4$. [ThreeFull40](ThreeFull40.lean) and [NoFourWide40](NoFourWide40.lean) force the space of full column maps to have dimension exactly three. See the last case below. |
| $z=0,1$ | [NoPlane40](NoPlane40.lean) gives the family of charts used in the small dimensions. Positivity rules out zero. At one, the dimension forced on the projected first conductor contradicts the five-dimensional exclusion. |
| $z=2$ | [FreeLow40](FreeLow40.lean) and [CommonLift40](CommonLift40.lean) obtain a fixed five-dimensional lift. [LowFive40](LowFive40.lean) derives a rank loss incompatible with that lift. |
| $z=3$ and $z_*=0$ | [QuadraticUpper40](QuadraticUpper40.lean) bounds $\dim M_*^2$ by eight. [QuadraticLower40](QuadraticLower40.lean) uses a singular quadratic relation and its derivative to contradict the constraints on the lifted plane. |
| $z=3$ and $z_*>0$ | [NoPositive40](NoPositive40.lean) reduces the surviving configuration to regular evaluation. [RegularDone40](RegularDone40.lean) excludes it. |

## The last case with three full column maps

Here $z=z_*=4$. Let $V=K^4$, let $H$ denote the three-dimensional space of full column maps, and write $T_h:V\to V$ for the operator indexed by $h\in H$. For $v\ne0$, the span of the $T_hv$ has dimension at least two. All images together span $V$. [NarrowThree40.lean](NarrowThree40.lean) collects these facts.

* [OneGlobal40.lean](OneGlobal40.lean) excludes a nonzero rank-one operator. Its numerical contradiction uses the dimension estimates for Hankel matrices in [HankelBudget40.lean](HankelBudget40.lean), including the strict inequality at the boundary.
* [AxisPlane40.lean](AxisPlane40.lean) obtains a configuration called a `Pole` in [Pole40.lean](Pole40.lean). For a generic hyperplane $U=\ker f$ there are $0\ne y\in U$, $0\ne i\in H$ and a plane $E=\{T_hy:h\in H\}$ with $T_i(U)\subseteq E$. There are also nonzero linear forms $b$ on $V$ and $α$ on $H$ for which $b(T_hv)=α(h)l(v)$ on $U$, where $l(y)=0$ and $l$ is nonzero on $U$. The pole includes further compatibility conditions used in the rank cases.
* [PoleLeft40.lean](PoleLeft40.lean) and [Stationary40.lean](Stationary40.lean) upgrade the equation to $b(T_hv)=α(h)p(v)$ on all of $V$, where $p|_U=l|_U$. They also show that derivations fixing the coefficients of $T$ preserve $\ker α$ in the moving coordinates and send $p$ to a scalar multiple of itself.
* If $T_i$ has rank at least three, [Steep40.lean](Steep40.lean) first moves the hyperplane transversely to a kernel vector. A second motion with derivative $f'=p$ forces incompatible images modulo $E$.
* If $T_i$ has rank two, [FlatMoves40.lean](FlatMoves40.lean) differentiates a kernel equation three times. [FlatProportional40.lean](FlatProportional40.lean) proves that each parameter derivative of $i$ is proportional to $i$. [PoleFlat40.lean](PoleFlat40.lean) then forces a nonzero argument at which evaluation has dimension at most one. This contradicts the evaluation bound.

### Why the row cannot move projectively

The common step in [Stationary40.lean](Stationary40.lean) can be seen directly. Differentiate the global equation twice, writing primes for derivatives. Choose a nonzero vector annihilated by $p,p',p''$. Its evaluations are killed by $b,b',b''$. If $b,b'$ are independent, their common kernel must be the whole evaluation plane at that vector, so $b''$ vanishes on that plane too.

Now take $α(h)=0$ and $p(w)=0$. Both $b$ and $b'$ kill $T_hw$. Applying the preceding observation to $b''$ and using the second derivative gives $2α(h')p'(w)=0$. Either every such derivative $h'$ stays in $\ker α$, or $p'$ kills $\ker p$. In the first case the operators indexed by $\ker α$ all land in one plane. In the second case evaluation on $\ker p$ lands in one plane. [NoSharedPlane40.lean](NoSharedPlane40.lean) and [NoFixedPlane40.lean](NoFixedPlane40.lean) exclude these alternatives. Thus $b'$ is proportional to $b$, and differentiating the equation once gives the required stability of $α$ and $p$.

## Dependencies and attribution

The conductor method and formalization build on Andrey Ivanov's [MMRank](https://github.com/AIV5/mmrank21/tree/d61cecdb1893b34b582bf9ad34ba0e39385328a5). The proof uses the rectangular results of [YangBounds](https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean). [The Lake manifest](lake-manifest.json) pins the dependency revisions. [source-map.json](source-map.json) records the development location of each proof module before assembly. The research and formalization used OpenAI Codex under human direction. A successful local check does not imply independent mathematical review or acceptance by Leaps in Bounds.
