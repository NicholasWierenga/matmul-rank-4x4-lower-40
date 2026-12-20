# Choosing parameters for a fixed formula

[Contents](README.md) · [Previous chapter](conductors.md) · [Next chapter](rectangular.md) · [PDF](rank40.pdf)

A formula of length 39 could be extremely special. Its coefficient matrices might have repeated row or column directions. What we can choose freely are the column $\eta$ and the hyperplane of rows $\ker f$ used to study it. The order in which we choose these parameters matters.

## Open sets along lines

Call a set $S$ of vectors *line-open* if, for every $a\in S$ and every vector $v$, only finitely many $t\in K$ have $a+tv\notin S$. The nonvanishing locus of a polynomial has this property. Intersections of finitely many line-open sets are line-open. Two nonempty such sets in the same vector space meet. Indeed, take a point in each and use the line joining them. Each condition excludes only finitely many points of that line over the infinite field $K$. Induction gives the finite intersection rule used throughout. See [OpenLine](../OpenLine.lean#L10).

In a family of matrices with polynomial entries, maximal rank holds on a nonempty line-open set. Take a minor witnessing the maximal rank and keep it nonzero. More generally any fixed lower bound on rank defines a line-open set, possibly empty. An upper bound on kernel dimension has the same property.

These facts explain why one can impose conditions simultaneously on every subset $G$ of the labels. There are a great many subsets, but finitely many. They also explain what *dense* will mean in the proofs below. A choice is available densely if it can be made inside **any** prescribed nonempty line-open set. Two arbitrary dense sets in this sense need not intersect. When a proof needs two properties at the same point, it arranges an open condition first or proves their joint availability.

## Preparing the distinguished column

Fix a nonzero-term formula. Write $S_G=\operatorname{span}\{U_i:i\in G\}$ and

$$
 \mathcal C_G=\{p\in V\mid p u\in S_G\text{ for every row }u\}.
$$

The space $\mathcal C_G$ consists of the columns whose entire family of outer products belongs to $S_G$. In particular $\mathcal C_G\subseteq S_G\eta$ for $\eta\ne0$, by choosing $u\eta=1$.

Here is the precise generic input to the case analysis. [Data](../Setup39.lean#L58) is a package containing a formula, a column, a nonempty line-open set $S$ of centers, and an integer $z$. The [preparation lemma](../DataOnOpen40.lean#L13) says that for **every** length-39 formula with nonzero terms, on a nonempty line-open set of columns $\eta$ one can rescale the formula and find $S,z$ giving this package. The exact conditions are those of [Prepared](../Direction.lean#L136), [Window](../Window.lean#L11) and the three additional tests below.

* **Maximality.** For every $G$, the dimension of $S_G\eta$ is maximal among all evaluations $S_Gx$. This was used in the no-zero-divisor argument.
* **A plane condition.** There is no two-dimensional space $F$ of rows annihilating $\eta$ such that $F$ meets every left kernel $\{v:vV_i=0\}$ nontrivially. This is [Thin](../ThinRows.lean#L13). Its availability uses a genuine length-39 estimate, [thin_open](../KernelPlanes39.lean#L137).
* **Three coordinates.** On any three labels, the restriction of $B_0$ is the same as that of the whole image of $\beta$. In other words, for each $B$ there is a $B'$ with $B'\eta=0$ giving the same three specified coefficients. This is [Triples](../TripleOpen.lean#L13). The proof uses preservation of the rank of a map to a space of dimension at most three under this restriction.

In the first preparation we have $\eta\ne0$, $\mathbf1\in M_*$, and no zero divisors between $M_*$ and $B_0$. The column avoids the proper column spaces of all $V_i$. More generally, if the sum of the column spaces of any group of $V_i$ contains $\eta$, that sum is all of $V$. If $U_i\eta\in\mathcal C_G$ for $i\in G$, the whole image of $U_i$ belongs to $\mathcal C_G$. Also, if $U_i\eta$ and $U_j\eta$ are dependent then $U_ix,U_jx$ are dependent for every $x$. The latter implication is obtained by avoiding the zero set of one nonzero two-row minor for each pair for which there is such a minor.

To see how the pieces fit together, intersect the open sets for these tests with the nonzero conditions $U_i\eta\ne0$. A finite union of proper hyperplanes does not fill the row space, so some $u_0$ has $u_0U_i\eta\ne0$ for all $i$. Use the rescaling of the preceding chapter. It leaves each $S_G$ and its column core fixed, and it leaves $\beta$ unchanged. Hence the tests survive. This describes the simultaneous choice in [data_open](../DataOnOpen40.lean#L13). The two more specialized assertions about planes and triples are invoked here with their cited Lean proofs.

## A window of hyperplanes

For a center $f\ne0$, write $U_f=\ker f$ and $Z_f=(B_0:m(U_f))$ in the fixed coordinates. A *chart* is given by a $3\times4$ matrix $J$ of row rank three with $Jf=0$ and a right inverse $R$ with $JR=1$. Row multiplication $x\mapsto xJ$ identifies $K^3$ with $U_f$. Acting on columns, $J$ has kernel $Kf$.

The [center lemma](../Centers.lean#L65) gives a nonempty polynomial open set of centers for which one has, after a further rescaling, the conclusions of [Center](../Centers.lean#L11). In particular the chart has a unit word. It preserves the dimension of every proper evaluated span $S_G\eta$ and every proper core $\mathcal C_G$, because $f$ avoids those spaces. Also $W_i f\ne0$ for all $i$. The additional finite tests on the projected labels are specified in [Ready](../Ready.lean#L18) and [Center](../Centers.lean#L11). When we use a technical bound proved for these charts, the full center lemma, including those tests, is understood.

We can shrink the set of centers so that $z=\dim Z_f$ is constant. To see this without making an algebraic choice of $J$, take a point $f_0$ where the dimension is minimal on the chosen set, and pick a row $r$ with $rf_0=1$. On the set where $rf\ne0$, the linear map

$$
 P_f(u)=(rf)u-(uf)r
$$

has image $U_f$. Indeed it annihilates $f$ on the right and acts by the nonzero scalar $rf$ on $U_f$. Thus $Z_f$ is the kernel of the linear map

$$
 q\longmapsto\big(u\longmapsto [m(P_f(u))q]\big)
 \quad\text{into }\operatorname{Hom}(V,K^I/B_0).
$$

Its entries are linear in $f$. A minor that witnesses the rank at $f_0$ continues to be nonzero on a neighborhood in our sense. The kernel cannot get larger there, and by minimality cannot get smaller. This gives the desired nonempty set $S$. See [OpenProjection](../OpenProjection.lean#L14) and [window_exists](../Window.lean#L18).

The definition of the window uses the fixed normalization at $\eta$. If we change normalization again for a particular chart by $c$, the correspondence $q\mapsto cq$ identifies the second conductors, and

$$
 (c^{-1}m(u))(cq)=m(u)q.
$$

The matrix $B_q(u)$ is therefore unchanged under this identification. This is why restrictions of fixed full column maps can be compared across several moving charts.

## Derivations with prescribed values

Some arguments differentiate an identity whose coefficients also depend on the point chosen. No differentiable choice of bases, kernel vectors or eigenvectors in a neighborhood is required. We apply a derivation of the field to the actual equality at that point. In particular we differentiate **all** its entries, including entries of vectors subsequently chosen by an existence argument.

A derivation $\partial:K\to K$ over $\mathbb Q$ is additive, vanishes on $\mathbb Q$ and satisfies $\partial(ab)=a\,\partial b+b\,\partial a$. Call a tuple $v$ *free over* a finite set $C\subset K$ if for each tuple $w$ of the same size there exists a derivation with $\partial c=0$ for all $c\in C$ and $\partial v=w$ coordinatewise.

**Lemma.** Every nonempty line-open subset of a finite-dimensional coordinate space contains a point free over any specified finite $C$.

**Proof.** Choose a transcendence basis of $K$ over $\mathbb Q$. There are infinitely many basis elements, since otherwise $K$ would be algebraic over a countable field and hence countable. The coordinates of a chosen point $a$ in the open set and the members of $C$ are algebraic over a field generated by just finitely many of these elements.

Choose distinct basis elements $t_1,\ldots,t_s$ outside that finite set, one per coordinate. The partial derivatives with respect to the $t_i$ extend to $K$ because algebraic extensions in characteristic zero are separable. Concretely, if $x$ has minimal polynomial $P$ over the base field of a derivation, the extension must satisfy

$$
 \partial x=-\frac{(\partial P)(x)}{P'(x)},
$$

where $\partial P$ differentiates the coefficients and $P'(x)\ne0$. The partial derivatives kill the entries of $a$ and of $C$. Choose a positive integer $n$ so that $v=a+n(t_1,\ldots,t_s)$ remains in the open set. Only finitely many $n$ are excluded. The linear combination of these partial derivatives with coefficients $w_i/n$ sends $v$ to $w$ and kills $C$. The formal proof uses the basis of Kähler differentials in [Differentials40](../Differentials40.lean#L73).

For example, let $T:H\to\operatorname{End}(V)$ be a linear family of matrices and fix a basis of $H$. If $\partial$ kills the entries of the matrices indexed by that basis, and $h'$ is obtained by differentiating the coordinates of $h$ in the basis, then

$$
 \partial(T_hv)=T_{h'}v+T_h\partial v.
$$

In [PhysicalDiff40](../PhysicalDiff40.lean#L30) this rule is called `motion`. The choice of basis of $H$ stays fixed for this calculation. A condition such as $h\in\ker\lambda$ for a varying functional $\lambda$ need not imply $h'\in\ker\lambda$. Proving precisely that implication is an essential step later.

## Conditions needed at different stages

Two more open conditions occur in the final assembly.

1. The [mixed contraction condition](../OneGeneric40.lean#L15), called `Global.Generic`, concerns the linear maps
   $x\mapsto \sum_{i\in G}(W_i U_i x)_j V_i$
   for all subsets $G$ and coordinates $j$. If such a map vanishes at $\eta$, it must be identically zero. Avoid the finitely many proper kernels. The matrices $W_iU_i$ and $V_i$ are unchanged by the compensated rescaling.
2. The [inverse direction condition](../Polar40.lean#L17), called `Polar.Generic`, requires that dependence of $V_i^{-1}\eta$ and $V_j^{-1}\eta$ imply dependence for every column in place of $\eta$. Use the same minor argument as for the $U_i$. Singular matrices are assigned zero inverse here and introduce no restriction. Again this test survives rescaling.

The large dimensions and the case $z=4$ will be eliminated for all data satisfying the first extra condition. It follows that for every formula of length 39 with nonzero terms, the **full** dimension $z_*$ is at most three on some nonempty line-open set of columns. This is the meaning of [FullAtMost](../DataOnOpen40.lean#L61). To get a bound for the original coefficients we use the invariance of $z_*$ under rescaling, proved in [MultiplicationDefect](../MultiplicationDefect.lean#L69).

Only after obtaining this uniform assertion do we need the second condition. For a fixed starting formula the two open sets above can then be intersected with the preparation set. Choose $\eta$ in their intersection free over the entries of the original $U_i,V_i,W_i$. In the actual [assembly](../ReductionForty.lean) the constants are the union of [entries](../WordDerivation40.lean#L10) for the original formula and its twice-rotated version, which covers all three families. Freeness refers to the original coefficients. A rescaling chosen using $\eta$ may itself move. The proof retains the original formula wherever differentiation requires it.

---

Continue to [Chapter 3. The rectangular input and column support](rectangular.md).
