# The rectangular bound and column support

[Contents](README.md) · [Previous chapter](choices.md) · [Next chapter](large.md) · [PDF](rank40.pdf)

A structural question will recur. How many indices can have their $U_i$ supported in a fixed column space? To answer it, restrict the formula so those indices disappear. A rectangular multiplication problem remains. One must also count the relations among the surviving terms.

## The support inequality

Let $F\subset K^4$ be a $k$-space and $G\subseteq I$ a set of indices such that $\operatorname{im} U_i\subseteq F$ for all $i\in G$, using matrices on columns. Let

$$
 \mathcal T_G=\{C\mid \gamma_i(C)=0\text{ for }i\notin G\},\qquad
 \delta=\dim\mathcal T_G.
$$

Call $C$ a *supported test* if $C\in\mathcal T_G$. Denote by $h$ the dimension of the sum of the row spaces of all matrices in $\mathcal T_G$. We will prove

$$
 |G|-\delta\le 39-4k-r_k,\qquad
 |G|-\delta\ge 3h,
$$

where $r_k$ is any proved lower bound for the rectangular format with dimensions $4,4,4-k$.

For the first inequality, restrict $A$ by $A|_F=0$. In a basis adapted to $F$ this amounts to making $k$ columns zero. Since $\operatorname{tr}(U_iA)=\operatorname{tr}(AU_i)$, every index in $G$ disappears. The restricted products $BA$ have zero columns in the same positions.

If $C$ is supported, reconstruction gives $CB\in\operatorname{span}\{U_i:i\in G\}$ for all $B$, hence $\operatorname{im} C\subseteq F$ by taking $B=1$. Conversely, consider **all** tests $C$ with image in $F$. They form a space of dimension $4k$. They satisfy $\operatorname{tr}(CBA)=\operatorname{tr}(ACB)=0$ on the restricted inputs. Their coefficient lists on $I\setminus G$ thus supply relations on the remaining bilinear forms $\alpha_i(A)\beta_i(B)$. The kernel of this restriction of $\gamma$ is exactly $\mathcal T_G$, so we have $4k-\delta$ independent relations. Choosing a basis from the surviving bilinear forms expresses the restricted multiplication using at most

$$
 39-|G|-(4k-\delta)
$$

products. This is an upper bound on the rank of the rectangular problem, proving the first inequality. The formal argument uses reflection and compression in [Support](../Support.lean#L29).

For the second inequality, use a row $u_0$ with $m(u_0)=\mathbf1$. Consider the synthesis map $P:K^G\to K^{4\times4}$ defined by $P(e_i)=V_i$. Its range contains every $AC$ with $C\in\mathcal T_G$, by reconstruction. Such products span all matrices with rows in the joint row space, of dimension $4h$. On the other hand,

$$
 P(\gamma(C)|_G)=(\eta u_0)C=\eta(u_0 C).
$$

The image on this $\delta$-dimensional family therefore has dimension at most $h$. Rank-nullity gives $|G|\ge 4h+\delta-h$. See [the internal support estimate](https://github.com/AIV5/mmrank21/blob/d61cecdb1893b34b582bf9ad34ba0e39385328a5/MMRank/SupportedTestBudgets.lean#L66).

**Consequence.** For a line, the rectangular lower bound 33 gives $|G|-\delta\le2$. Hence $3h\le2$ and there are no nonzero supported tests. Thus $|G|\le2$. For a plane the [rectangular lower bound 26](../YangBridge.lean#L12) gives $|G|-\delta\le5$. The latter bound is used with its correction $\delta$. Cycling the three arrays and reflecting the trace identity give the corresponding statements in the other positions. Normalization can always be performed again since multiplication of individual matrices by nonzero scalars preserves these supports.

## The auxiliary bound of 33

**Proposition.** Over a field of characteristic zero, $R(\langle3,4,4\rangle)\ge33$.

The square proof uses [rectangular_three](../Bound33.lean#L40). The [linear forms version](../Bound33.lean#L44) describes an ordinary $3\times4$ by $4\times4$ product. Here we give the reduction and the two final contradictions. We use the cited structural results of the rectangular proof, which are proved independently of the length-39 argument.

After passing to an algebraic closure, a shorter formula would give one of length 32 with nonzero terms. In our trace convention $U_i$ has size $3\times4$, $V_i$ has size $4\times4$, and $W_i$ has size $4\times3$. Use the nonzero column $\eta\in K^4$ and the rescaling supplied by the [regular window lemma](../FirstRegular344.lean#L37). Here we use **all** rows $u\in K^3$, and [normalization](../RectNumbers.lean#L19) ensures that $1\in M$. Write $M=m(K^3)$, where $m(u)_i=uU_i\eta$. Define $B_0,N,D,Z,E$ as before with these sizes. In particular $\dim N=\dim B_0=12$. The alternating form argument gives

$$
 d+z\ge 3(12+12)-2\cdot32=8.
$$

The same lemma says that we can avoid the zeros of any prescribed nonzero polynomial in $\eta$ and arrange, by rescaling, its stated normalization and generic deletion conditions, with

$$
 4\le z\le6,\qquad d+2\le e\le6.
$$

The lower estimate for $e$ uses the absence of zero divisors between $M$ and $D$ in this rectangular window. The upper estimate and the restriction on $z$ are specific to the rectangular argument. We use them only in this chapter.

### A rank sum valid in every format

For the format with dimensions $p,q,s$, index the rows and columns of a square matrix by triples $(a,b,c)\in [p]\times[q]\times[s]$, where $[p]=\{1,\ldots,p\}$. For every term put

$$
 (F_i)_{(a,b,c),(a',b',c')}
    =(V_i)_{bc}(U_i)_{ab'}(W_i)_{c'a'}.
$$

The coefficient identities say $\sum_i F_i=1_{pqs}$. Each $F_i$ factors through $U_i$, since the left matrix in the factorization extracts row $a$ with weight $(V_i)_{bc}$ and the right matrix inserts column $b'$ with weight $(W_i)_{c'a'}$. It follows that

$$
 pqs\le\sum_i\operatorname{rank} U_i.
$$

Cyclic permutation gives the same lower bound for the sum of the ranks of $V_i$ or $W_i$. This is [cross_sum](../Cross334.lean#L17). In our rectangular problem all three sums are at least 48.

### Reduction to two triples

Also arrange that if the joint column space of a set of $V_i$ contains $\eta$, that space is all of $K^4$. This condition is polynomial open by [combined_open](../CombinedColumns344.lean#L26).

The only point where the displayed dimension inequalities do not suffice to separate the cases is when $z\ge5$ and $e\ge5$. The [pencil lemma](../PencilData344.lean#L26) then gives a two-dimensional response space $P$. Here $P$ is the span of the maps $q\mapsto bB_q(u)$, for rows $b\in K^4$ and arguments $u\in K^3$. For each $u\ne0$ the map from $b$ onto $P$ is surjective. Evaluation on words defines an injection

$$
 Z\hookrightarrow\operatorname{Hom}(P,\eta^\perp),\qquad
 q\mapsto (s\mapsto s(q)).
$$

Indeed, if all the evaluations vanish, all $B_q(u)$ vanish. Since $\mathbf1\in M$, the word $q$ itself vanishes. This is [encode_inj](../Encode344.lean#L49).

* If $z=6$, the injection is surjective since the target has dimension six. For every fixed nonzero $l\in P^*$ all maps $s\mapsto l(s)g$ with $g\in\eta^\perp$ would occur. The [no_pure lemma](../NoPure344.lean#L80) excludes exactly such a family for this pencil.
* If $z=5$, the image has codimension one. The [common direction lemma](../RelationFive344.lean#L96) and [projected rank argument](../RankAlt344.lean#L54) give a nonzero row $t$ with $t\eta=0$ such that for each $i$ either $tV_i=0$ or $\operatorname{rank}V_i\le1$. Let $G$ consist of those indices with $tV_i=0$. Their joint column space is in $\ker t$ and misses $\eta$ by our generic choice. It has dimension at most two, as $\eta\in\ker t$. Dimension at most one would make the rank sum at most 32. In dimension two the [two-dimensional support estimate](../CombinedColumns344.lean#L42) gives $|G|\le12$. The rank sum is then at most $32+12<48$.

It follows that if $z\ge5$, then $e\le4$, so $d\le2$, forcing $(z,d,e)=(6,2,4)$. When $z=4$, the same inequalities give $(4,4,6)$. The [window reduction](../ScaleLow344.lean#L14) keeps the freedom to avoid the zero set of any one prescribed nonzero polynomial while obtaining this alternative.

### The triple $(4,4,6)$

Let $L$ be the annihilator under the trace pairing of the six-dimensional matrix space $\gamma^{-1}(E)$. It consists of $4\times3$ matrices. For $T\in L$ and a row $g$ define the word

$$
 h(g,T)_i=gV_i T U_i\eta.
$$

Let $\Omega$ be the span of these words, and $\Delta$ the span obtained by imposing $g\eta=0$. Put $\Gamma(x)=\sum_i x_iW_i$. The coefficient identity gives

$$
 \Gamma(h(g,T))=(g\eta)T.
$$

For example, expand an entry of the left side and contract the three coefficient matrices. The indices of $T$ become precisely the free output indices while the remaining contraction is $g\eta$. Thus the image of $\Omega$ contains $L$ and its kernel contains $\Delta$. In particular

$$
 \dim\Omega\ge6+\dim\Delta .
$$

See [FourSpace344](../FourSpace344.lean#L40).

Here are the geometric inputs to the dimension argument. They apply to the normalized window at length 32 with $z=4$ and $e=6$, in characteristic zero.

1. [FourChart344](../FourChart344.lean#L47) supplies a basis $p,q,r$ of the argument space and two column maps $A,B$ with $Aq=Bp$ and $Ar=Bq$. Write $X=m(p)$, $Y=m(q)$, $Z'=m(r)$. All coordinates of $X$ are nonzero.
2. The [two dimension estimates](../FourProduct344.lean#L115) give $\dim\Delta=2$ and $\dim M\Delta\le4$. The key to the second inequality is the family of alternating relations. Given $g_1,g_2\in\eta^\perp$, set $s(u)_i=g_1V_iAu+g_2V_iBu$. The three words
   $Ys(r)-Z's(q)$, $Z's(p)-Xs(r)$, $Xs(q)-Ys(p)$
   belong to $\Delta$ by [the skew identities](../FourRead344.lean#L74). Their combination with coefficients $X,Y,Z'$ is zero. The [kernel estimate](../FourRead344.lean#L147) gives at least two independent triples in this way. The map from $\Delta^3$ onto $M\Delta$ therefore has rank at most $6-2$.

Put $F=M\Delta$. The multiplication map $F^3\to MF$ with coefficients $X,Y,Z'$ has the following kernel elements for $u,v\in\Delta$

$$
 ( -Yu-Z'v,\ Xu,\ Xv ).
$$

They span four dimensions because $X$ is nonzero at every coordinate. If the kernel has dimension at least five, then $\dim MF\le3\cdot4-5=7$. If the kernel has dimension exactly four, the extra relations $(0,Z'w,-Yw)$ for $w\in\Delta$ are of the displayed form. Hence $Z'\Delta,Y\Delta\subseteq X\Delta$, and $F=X\Delta$ has dimension two. Again $\dim MF\le7$. This proves the [second product estimate](../FourSecond344.lean#L67).

We now need one comparison between the restricted and unrestricted rows $g$. Put $Q=XZ'-Y^2$ and $J_0=\{i:Q_i=0\}$. We use the **conic interpolation and lifting lemmas**. In the above chart, assume that the $V_i$ are nonzero and the direction satisfies the following conditions.

* It avoids $\operatorname{span}(V_i e_k,V_j e_k)$ for every pair and every coordinate vector $e_k$.
* It avoids the image of every matrix $V_i-tV_j$ of rank at most two, for $t\in K$.
* For each subset of indices the middle matrices on that subset satisfy the generic column condition [Good](../FourColumns344.lean#L105). This is a restriction on how an at-most-four-dimensional space of words can contain the images of all the maps $g\mapsto (gV_i x)_i$ restricted to $g\eta=0$. The precise alternative in that lemma is used in [lift_read](../FourLift344.lean#L102).

The first condition avoids finitely many spaces of dimension at most two. The second, which involves an infinite family, is proved on a polynomial open set by [the pencil avoidance lemma](../FourAvoid344.lean#L81). The last holds on a polynomial open set by the [generic column theorem](../FourColumns344.lean#L132) applied to all subsets. Thus all these conditions can be imposed by avoiding the zero set of one nonzero polynomial. For such a direction, the conclusions of [interpolate](../FourFull344.lean#L62) and [quad_total](../FourDone344.lean#L20) are

$$
 \Omega|_{J_0}\subseteq\Delta|_{J_0},\qquad Q\Omega\subseteq M^2\Delta .
$$

The distinction between these conclusions is essential. Multiplying by $Q$ discards all information on the conic. Interpolation is exactly the estimate for the discarded coordinates. On the kernel of restriction to $J_0$, multiplication by $Q$ is injective. It maps this kernel in $\Omega$ into the corresponding kernel in $M^2\Delta$. Meanwhile $\Delta\subseteq M^2\Delta$ because $1\in M$. Adding the two rank-nullity comparisons gives

$$
 8\le\dim\Omega\le\dim M^2\Delta\le7.
$$

This is the contradiction of [FourDone344](../FourDone344.lean#L34).

### The triple $(6,2,4)$

Here the argument varies $\eta$. Suppose this triple survives every polynomial avoidance condition, so that its normalized realizations meet the nonvanishing set of every nonzero polynomial. Call such a set of directions *thick*. A thick set split into finitely many parts has a thick part. Otherwise multiplying the polynomials whose nonvanishing loci the parts miss would contradict thickness. This elementary point permits a choice of **discrete** data while the matrices in the chart may vary.

The [new chart](../BaseConic344.lean#L59) has its own basis $p,q,r$ of $K^3$ and [basis](../ConicPair344.lean#L23) $l,w$ of $D$ with

$$
 X=m(p),\qquad X_i\ne0,\qquad m(q)l=Xw,\qquad m(r)l=m(q)w.
$$

Set $t_i=m(q)_i/X_i$. The new [conic condition](../ChartTrace344.lean#L47) is $m(r)_i/X_i=t_i^2$. Evaluation $C\mapsto pC$ identifies $\gamma^{-1}(E)$ with the four-space of rows. The [operator](../CyclicOps344.lean#L26) taking $pC$ to $qC$ has four distinct eigenvalues by the splitting lemma below. An ordinary parameter is one different from all four.

We use the following consequences of the six-dimensional analysis for a length-32 formula with nonzero terms and a thick set of realizations of the normalized $(6,2,4)$ window.

1. The [chart construction](../BaseConic344.lean#L88), [splitting lemma](../SixSpec344.lean#L27) and [finite choice](../SixFixed344.lean#L30) produce a thick set with one fixed [pattern](../SixMatch344.lean#L30). This records a choice of labels for the four eigenvalues, the support $J_D$ of $D$, which points lie on the conic, and which pairs have equal parameter. It does not fix the numerical eigenvalues.
2. In a realization of this pattern, $|J_D|\ge17$ by [seventeen](../SixMass344.lean#L103). Choose an [active index](../SixMass344.lean#L88) $k\in J_D$ with ordinary $t_k$. The [support](../SixShift344.lean#L53) of $w-t_k l$ consists of the indices $i\in J_D$ with $t_i\ne t_k$. The [mass lemma](../SixMass344.lean#L28) gives at least sixteen remaining coordinates because their middle matrices span the full sixteen-dimensional space. The killed coordinate is also in the support of $D$.
3. Thickness with this fixed pattern forces $\operatorname{rank} U_i\le1$ on $J_D$ by [live_rank](../SixFixed344.lean#L75), and $\operatorname{rank} U_i\le2$ everywhere by [every_two](../SixDone344.lean#L29). For the first assertion, the projective direction of $U_i\eta$ is fixed on a thick set. Vanishing of its two-row minors with that fixed direction then holds identically. The second assertion also has to treat labels outside the conic and uses the compatibility of the parameter ratios across realizations.

The matrices here can be read in the original formula because multiplication by nonzero scalars changes neither ranks nor projective directions. Summing the rank bounds gives

$$
 48\le\sum_i\operatorname{rank}U_i\le2\cdot32-|J_D|\le47.
$$

Thus the directions realizing this case miss the nonvanishing set of some nonzero polynomial, as asserted in [avoid_six](../SixDone344.lean#L67).

### Combining the exclusions

Take the product of the avoidance polynomials for the two triples, including the finitely many two-column tests. It is nonzero. The window reduction gives a direction at which it does not vanish and at which one of the two triples occurs. Both have just been excluded there. This proves the rectangular proposition, with the final quantifiers as in [exclude32](../Bound33.lean#L16). In particular the support estimate for a line at square length 39 is now unconditional.

---

Continue to [Chapter 4. Eliminating dimensions five and above](large.md).
