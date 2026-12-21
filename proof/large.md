# Eliminating dimensions five and above

[Contents](README.md) · [Previous chapter](rectangular.md) · [Next chapter](four.md) · [PDF](rank40.pdf)

Work over the uncountable algebraically closed field $K$ of characteristic zero, with $V=K^4$ and the dot product identifying the two copies of $V$ used for rows and columns. We prove the uniform bound

$$
\boxed{z\le 4}
$$

for every choice of the normalized length-$39$ [data](../Setup39.lean#L62), assuming the [rectangular bound of $33$](../Bound33.lean#L40). Uniformity will allow the same conclusion for any cyclic ordering of the three factors.

Write $U_f=\ker f$, $M_f=m(U_f)$ and $Z_f=(B_0:M_f)$. On a given chart, $D=(N:M_f)$ and $d=\dim D$. In the [window](../Window.lean#L15) the centers $f$ range over a nonempty set $S$ of nonzero covectors, and $\dim Z_f=z$ throughout $S$. The openness used below means that every line $f+\lambda g$ from a point of the set stays in it for all but finitely many $\lambda$ ([OpenLine](../OpenLine.lean#L14)). We may shrink $S$ to any nonempty subset with this property. We retain the genericity conditions of the data, including those on the coefficient matrices, whenever we invoke a lemma for this window.

## The cost of restricting the rows

Put $F=\eta^\perp$, so $\dim F=3$. The full conductor $Z_*=(B_0:M_*)$ of dimension $z_*$ lies in every $Z_f$. To measure the difference, use the linear map

$$
\partial w\colon u\longmapsto m(u)w\bmod B_0
\qquad (w\in K^I).
$$

Its kernel is $Z_*$, and $w\in Z_f$ precisely when $\partial w=f\otimes q$ for some $q\in K^I/B_0$, with $(f\otimes q)(u)=f(u)q$. Thus the possible $q$ at each center form a space of dimension $z-z_*$ ([global_fibre](../GlobalDefect.lean#L34)).

Our [normalization](../Direction.lean#L140) gives $1\in M_*$ and $m(u)w\ne0$ for $u\ne0$ and $0\ne w\in B_0$. At a chosen center we can also arrange $m(p)=1$ with $p\in U_f$. This second normalization divides the first coefficient lists by a coordinatewise unit $c$, leaves $\beta$ fixed and multiplies the output matrices by $c$. It sends every $Z_g$ and $Z_*$ to their multiples by $c$, preserving $m(u)w$ under the identification $w\mapsto cw$ ([rescale_product](../RescaledCenter.lean#L16), [full_dim_rescale](../MultiplicationDefect.lean#L73)). Since $N$ scales by $c$, the first conductor scales by $c^2$ and its dimension is unchanged.

In these latter coordinates choose three independent $g_j\in S$ vanishing on $p$. They exist because the slice through $f$ is open in the three-space $p^\perp$ and thus spans it. Each $Z_{g_j}$ lies in $B_0$ since $m(p)=1$. Their images under $\partial$ sum directly by independence of the $g_j$. The sum of the three conductors contains $\ker\partial$, giving

$$
z_*+3(z-z_*)\le \dim B_0=12.
$$

This is the [defect inequality](../FullLower.lean#L41). We use the sharper numerical lemma [Data.possible](../Reduction39.lean#L49) under the same data. It gives $z\le9$, $z_*=z$ for $z\ge8$, $z_*\ge6$ for $z=7$, and $z_*\ge5$ for $z=6$. These refinements use the equality case and the exclusion of intermediate dimensions in [no_intermediate](../CommonHigh39.lean#L111).

## Two spaces of bilinear maps

For $w\in Z_*$ define $B_w(u)$ by

$$
\beta(B_w(u))=m(u)w,\qquad B_w(u)\eta=0.
$$

Existence follows from the conductor condition and uniqueness from injectivity of $\beta$. The same definition works for $w\in Z_f$ on $U_f$. In particular the matrices agree on restriction, even after the change of normalization ([compare_realize](../FullSecond.lean#L90)). We use the original coordinates unless a chart normalization is specified. Define

$$
Q(u,x)(w)=x B_w(u),\qquad
Y=\operatorname{span}\{Q(u,x):u,x\in V\}\subseteq\operatorname{Hom}(Z_*,F).
$$

Here $x$ acts as a row. Write $Q_u=Q(u,-)$. Recall that $H$ is spanned by the maps $u\mapsto B_w(u)b$ for $w\in Z_*$ and $b\in V$. The scalar forms $\phi(Q(u,x))$ for $\phi\in Y^*$ are precisely the forms $x\cdot T_hu$ for $h\in H$, since evaluations at $w$ followed by pairing with a column span the dual of $Y$. Hence $\dim Y=t_*$ ([three_equal](../ThreeFull40.lean#L33)). This dimension and all kernels of $Q_u$ are unchanged by rescaling, since corresponding words give the same matrices. For $u\ne0$ the map $w\mapsto B_w(u)$ is injective by the no-zero-divisor property and $Z_*\subseteq B_0$. Since each $B_w(u)$ kills $\eta$ and has left kernel containing $\ker Q_u$, we have

$$
z_*\le 3\operatorname{rank} Q_u.
\tag{1}
$$

Evaluation at $w$ defines the **table** $P_w:Y\to F$, with $P_w Q(u,x)=xB_w(u)$. Thus $w\mapsto P_w$ is injective ([table_inj](../FullTable.lean#L89)).

Write $\Gamma(y)=\sum_i y_i W_i$ for the combination of output matrices, so $\Gamma(\alpha(A)\beta(B))=BA$. Consider the second family

$$
\Psi(y)(u,x)=x\Gamma(m(u)y),\qquad
\mathcal W=\operatorname{im}\Psi,\qquad \rho=\dim\mathcal W.
$$

The two rescaling factors cancel in $\Psi$ ([same_dual](../QuietBudget.lean#L72)). The identity $\Psi(\beta(B))(u,x)=(x\cdot B\eta)u$ gives $B_0\subseteq\ker\Psi$, hence $\rho\le27$. It also gives all four dimensions of maps $(u,x)\mapsto (x\cdot s)u$, called diagonals. Moreover

$$
\Psi(w\alpha(A))(u,x)=xB_w(u)A
$$

shows that $\mathcal W$ contains the $4t_*$-dimensional space $\mathcal P$ of all maps $RQ$ with $R:Y\to V$ linear. Indeed, extend $R$ to $\operatorname{Hom}(Z_*,F)$ and expand it in evaluations on a basis of $Z_*$. Write $\mathcal C$ for the sum of $\mathcal P$ and the diagonals ([probes_sub](../DualEmbedding.lean#L82)).

It follows that $t_*\le6$. If $t_*=6$, take $p$ with $m(p)=1$. For any $x\ne0$ evaluation of $\mathcal W$ at $(p,x)$ is onto $V$ since the $W_i$ span all matrices. Its kernel has dimension at most $23$ and cannot contain $\mathcal P$, so $Q_p$ is injective. A nonzero diagonal $RQ(u,x)=(x\cdot s)u$ would make $R$ surjective, with two-dimensional kernel containing $Q_p(s^\perp)$ of dimension three. Thus $\dim\mathcal C=24+4>27$, impossible. We have proved [full_five](../FullFive39.lean#L101),

$$
t_*\le5.
$$

The same argument shows that if some $Q_p$ has rank at least three, then $\dim\mathcal C=4t_*+4$. Indeed $Q_p(s^\perp)$ has dimension at least two, whereas a surjection $Y\to V$ now has kernel dimension at most one.

## Seven or more dimensions

Suppose $z_*\ge7$. On a normalized chart, [span_at_seven](../AtMostSeven39.lean#L19) gives $t_*=4$. For the lower bound, (1) gives rank at least three everywhere off zero. If $t_*=3$, the dual maps $Q_u^*$ would give a bilinear map $V\times Y^*\to V^*$ without zero divisors, impossible since $4+3-1>4$. The upper bound uses two technical results. With $z_*\ge7$ and $t_*=5$ the chart forces $\rho=27$ ([full_dual](../DualTwentySeven.lean#L67)), while $\rho=27$ implies $z_*\le t_*+1$ ([dual_limit](../MixedProduct.lean#L59)).

We will repeatedly use the projective dimension theorem over $K$. A subspace of dimension greater than $(a-1)(b-1)$ in an $a$ by $b$ matrix space contains a nonzero rank-one matrix, by intersection with the Segre variety of projective dimension $a+b-2$. Applied to the kernel on a tensor product, this gives the product growth bound $a+b-1$ for a bilinear map without zero divisors.

Write $\beta_i(B)=\operatorname{tr}(V_iB)$. By [thin_select](../ThinSelect.lean#L34) some $h\mapsto hV_i$ on $F$ has rank at least two, and [no_kernel_large](../NoKernelLarge.lean#L19) says it is then injective under $z_*\ge7$, $t_*=4$. If $z_*\ge8$, the tables with $w_i=0$ have dimension at least seven in $\operatorname{Hom}(Y,F)$. They contain $P_w=h\otimes\phi$ of rank one, where $P_w(y)=\phi(y)h$. Then $B_w(u)=a(u)h$ for a column $a(u)$ depending linearly on $u$. Since $B_w(u)\ne0$ for $u\ne0$, $a$ is invertible. But $0=m(u)_i w_i=hV_i a(u)$ for every $u$, contradicting injectivity. This proves [Data.seven](../AtMostSeven39.lean#L42) by the numerical lemma.

For $z=7$, [Section.no_six](../ExactSeven39.lean#L66) excludes $z_*=6$, so $z_*=7$. The lemma [decomposable](../Decomposable39.lean#L31) supplies a normalized chart at $\eta$ with $\dim\ker\Psi\le15$ and a rank-one table $P_w=h\otimes\phi$. It also retains the following genericity property. Any sum of column spaces of the $V_i$ that contains $\eta$ is all of $V$. The table again follows by dimension. For the kernel estimate, [free_seven](../FreeSeven39.lean#L38) supplies a center with no plane of rows in $U_f$ killed by a fixed $x\ne0$ under $Q$. On its normalized chart [no_raw](../FreeSeven39.lean#L66) and [silent_limit](../SilentLimit39.lean#L73) give $d\le1$, which implies the estimate by [fifteen](../Fifteen39.lean#L37).

### The exchange identity

We give the contradiction for any such rank-one table and kernel estimate. Put $L=\ker h$ and $J(C)=w\alpha(C)$. Under the hypotheses just stated, [Decomposable.zeros](../Inactive39.lean#L70) bounds the number of zeros of $w$ by seven. Thus $\dim\ker J\le1$ by the supported-space bound applied after cyclic rotation ([Decomposable.one](../Weighted39.lean#L52)). If $\operatorname{im}C\subseteq L$, then $B_w(u)C=0$ for every $u$, hence $J(C)\in\ker\Psi$. Requiring $J(C)\in B_0$ imposes at most $15-12=3$ conditions on this twelve-dimensional matrix space. On the resulting space $\mathcal A$, define $B(C)$ by $\beta(B(C))=J(C)$. We have

$$
\dim\mathcal A\ge9,\quad \dim\ker B\le1,\quad
B(C)E=B(E)C\qquad(C,E\in\mathcal A).
$$

Both products equal $\Gamma(w\alpha(C)\alpha(E))$ ([Decomposable.exchange](../Exchange39.lean#L69)).

For each row $x$ let $R_x=\{xB(C):C\in\mathcal A\}$, let $K_x$ be the kernel of this row map, and put $L_x=L\cap R_x^\perp$. The exchange identity gives $\operatorname{im}C\subseteq L_x$ for $C\in K_x$. Therefore, with $r=\dim R_x$,

$$
9-r\le\dim K_x\le4(4-r),
$$

so $r\le2$. Two row kernels intersect in dimension at least five, forcing $\dim(L_x\cap L_y)\ge2$ for all $x,y$. The subspace of $C$ for which $B(C)$ annihilates $L$ has dimension at most $4+1=5$. Consequently some $L_x$ is proper in $L$ and thus is a plane contained in every $L_y$. For $C\in K_x$ every $B(E)$ kills $\operatorname{im}C$, so $B(C)E=0$ for all $E$. The columns of the $E$ span $L$, since a plane would allow only eight matrix dimensions. Hence $\dim K_x\le5$, contradicting $\dim K_x\ge7$. This proves [Data.six](../AtMostSix39.lean#L17) by [Exchange.impossible](../CommonExchange39.lean#L58).

## Eliminating the dimension increases at six and five

### Six projected words and five full words

Suppose $z=6$ and $z_*=5$. The representation lemma [setup_representation](../RepresentationSix39.lean#L49) gives a four-dimensional space $J\subseteq\operatorname{End}(V)$, a nonzero $\bar q\in K^I/B_0$ and a linear lift $\sigma:V^*\to K^I$ with $\partial\sigma(f)=f\otimes\bar q$. Put $X=Z_*\oplus V^*$ and $j(w,f)=w+\sigma(f)$. Then $j$ is injective by applying $\partial$. The [representation](../Adjusted39.lean#L66) supplies a word $q$ representing $\bar q$ and a linear map $A:X\to J\otimes F$ satisfying

$$
m(u)j(w,f)=\beta(A(w,f)(u))+f(u)q.
$$

For $D'\in J$ and $h\in F$, we view $D'\otimes h$ as the matrix-valued function $u\mapsto (D'u)h$. The ambient table space has dimension twelve.

We use three technical facts for this representation. The image of $A$ has dimension at most eight by [not_nine](../AvoidPlane40.lean#L72). Since $\dim X=9$, its kernel is nonzero. Then [kernel](../Kernel39.lean#L68) gives $\dim\ker A\le1$ and injectivity of evaluation at every $u\ne0$ on $\operatorname{im} A$. For both lemmas the required reduction is supplied by [pool_reduction](../Pool39.lean#L33) for $B_0+Kq$, since $\dim M_*=4$ and $M_*j(X)\subseteq B_0+Kq$. Finally [wide_off](../QuietLabel40.lean#L82) gives an index $i$ with $q_i=0$ and $\dim(FV_i)\ge2$.

Thus $A$ has rank eight. The linear map $\ell:T\mapsto (u\mapsto\beta_i(T(u)))$ has rank at most one on $\operatorname{im} A$, by the displayed identity. On $J\otimes F$ it has rank four. Otherwise some $u\ne0$ annihilates its image. Testing $(D'u)h$ shows that $FV_i$ kills every $D'u$, hence all columns of $A(w,f)(u)$. This leaves at most $2\cdot3=6$ dimensions of matrices since they also kill $\eta$, contrary to injective evaluation.

Consequently $\ker\ell$ has dimension eight and contains at least seven dimensions of $\operatorname{im} A$. Their intersection contains a nonzero $D'\otimes h$ by the Segre bound. Injective evaluation makes $D'$ invertible, so $hV_iD'=0$ implies $hV_i=0$. Now all four dimensions $J\otimes Kh$ belong to $\ker\ell$. At most one of these dimensions can belong to $\operatorname{im} A$, since a pencil of square matrices over $K$ contains a singular member. This would require at least $7+4-1=10$ dimensions in $\ker\ell$. This is [not_eight](../NoEight40.lean#L60). Together with the numerical lemma it proves that $z=6$ forces $z_*=6$ ([Data.exact_six](../ExactSix40.lean#L51)).

### Five projected words and fewer full words

Suppose $z=5$ and $z_*<5$. Let $H_f$ be the span of $u\mapsto B_w(u)b$ on $U_f$ for $w\in Z_f$, $b\in V$, and let $\mathcal W_f$ be the restriction of $\mathcal W$ to $U_f\times V$. The projected first conductor has positive dimension on every normalized chart, since [budget](../Projected.lean#L45) gives $84\le d+5+2\cdot39$.

We invoke the following results on varying $f$. In each, the data and rectangular bound remain in force.

* For $z_*\le3$, [fixed_plane](../FixedFive40.lean#L117) gives $z_*=3$ and a plane $P\subset K^I/B_0$ such that $V^*\otimes P\subseteq\operatorname{im}\partial$ and the inverse image of $P$ in $K^I$ lies in $\ker\Psi$. The latter assertion gives $\rho\le39-(12+2)=25$.
* For $z_*=4$, [chart_twenty_five](../ChartStrand40.lean#L64) gives $\dim\mathcal W_f\le25$ after shrinking $S$. Here the bound concerns the restriction and allows $\rho=26$.
* In either case $\dim\mathcal W_f\le25$ on a nonempty open window. For $z=5>z_*$, this and positivity of every chart's first conductor give $\dim H_f\le3$ after another shrinking, by [five_three_open_of_charts](../FiveThreeOpen40.lean#L74).

For $z_*=4$ the last conclusion contradicts [FiveJump.no_three](../NoThreeStrand40.lean#L139), which excludes a whole window with $\dim H_f\le3$ for $(z,z_*)=(5,4)$. For $z_*=3$ apply [no_small_field](../SmallField40.lean#L985). For $z\ge4$ and $z_*\ge2$, it excludes a plane $P$ with $V^*\otimes P\subseteq\operatorname{im}\partial$ if $\dim H_f\le3$ on a nonempty open subwindow. The plane condition gives eight independent lifts modulo $Z_*$, one for each product of basis elements of $V^*$ and $P$. We conclude that $z=5$ forces $z_*=5$.

## Two bounds on the dual dimension

We now have $z=z_*\in\{5,6\}$ in the cases left to exclude. Thus $Z_*=Z_f$ in the original normalization for every center. In particular the common left kernels of the projected matrices agree with $\ker Q_u$ on $U_f$.

We claim

$$
0<t_*\le z_*\ \Longrightarrow\ \rho\le26,\qquad
0<t_*<z_*\ \Longrightarrow\ \rho\le25.
\tag{2}
$$

For a second column $\theta$ consider the contraction $C_\theta:Z_*\to Y^*$ given by $C_\theta(w)(y)=P_w(y)\cdot\theta$. Its kernel consists of $w$ with $B_w(u)\theta=0$ for all $u$. For such $w$, put $m_\theta(v)=\alpha(\theta v)$. Then

$$
\Gamma(m(u)m_\theta(v)w)=B_w(u)\theta v=0.
$$

Suppose $\rho=27$. Then $\ker\Psi=B_0$, so $m_\theta(v)w=\beta(B'_v)$ with $B'_v\eta=0$. Also $B'_v\theta s=B'_s\theta v$ by commuting the two multipliers. Taking independent $v,s$ proves $B'_v\theta=0$ for all $v$. Thus

$$
(m(V)+m_\theta(V))w\subseteq\{\beta(B): B\eta=B\theta=0\}
$$

where $m(V)$ and $m_\theta(V)$ denote image spaces. By [plane_free](../FreePlane40.lean#L71), given the data, the rectangular bound and $\dim\ker\Psi\le15$, any complement of $K\eta$ contains a plane on which no nonzero $\theta$ admits a nonzero $w\in B_0$ satisfying this inclusion. But on this plane some $C_\theta$ with $\theta\ne0$ has nontrivial kernel. This follows from dimensions for $t_*<z_*$ and from a homogeneous determinant for $t_*=z_*>0$. This proves [no_dual_27](../NoDual27.lean#L67).

If $\rho=26$, write $\ker\Psi=B_0\oplus Kq$ and choose a linear functional taking value one on $q$ and zero on $B_0$. The mixed products above can now have a component along $q$. We use the diagonal identity [Gap.on_all](../DiagonalGap40.lean#L93) under the same data and rectangular bound, this one-dimensional extension, $\dim\ker\Psi\le15$ and $t_*<z_*$. It gives a linear $B:V\to V$ with $\Gamma(m_\theta(v)q)=(B\theta)v$ for all $\theta,v$. Thus $B\eta=0$ and $\Gamma(\alpha(A)(q-\beta(B)))=0$ for every matrix $A$, by spanning with rank-one matrices. A nonzero relation $y=q-\beta(B)$ would delete a term. Choose $i$ with $y_i\ne0$ and replace each $\beta_j$ by $\beta_j-(y_j/y_i)\beta_i$. The product is unchanged and the $i$th term vanishes, contradicting the earlier [square bound of $39$](../Rank39.lean#L17). Hence $q\in B_0$, a contradiction proving [no_dual_26](../NoDual26.lean#L106).

## The remaining response dimensions

First, $t_*\ge4$. If $t_*\le3$, at least five dimensions of tables in $\operatorname{Hom}(Y,F)$ force a rank-one table by the Segre bound. Here we invoke [Cubic.exclude_pure](../FiveThree40.lean#L348), which excludes any such table for the data with the rectangular bound and $z_*\ge4$. To see the connection with the exchange identity, observe that a rank-one table gives an invertible column map $u\mapsto B_w(u)b=a(u)$ by choosing $hb=1$. On a normalized chart [Cubic.vanishing](../FiveThree40.lean#L222) says that existence of such a map at $z_*\ge4$ forces $(N:M_*)=0$. This conclusion is [rescaling invariant](../ScaleFirst40.lean#L49), and [FirstFlags.dual_small](../FiveThree40.lean#L96) then gives $\dim\ker\Psi\le15$. The exchange contradiction applies again.

### Counting evaluations at a row

For $r\ne0$ put $G_r=\{i:m(r)_i=0\}$ and

$$
s_r=\dim\{C:\operatorname{supp}\gamma(C)\subseteq G_r\}.
$$

For $0\ne r\in U_f$, $f\in S$, [row_supported_one](../SupportedOne40.lean#L73) gives $s_r\le1$ using the rectangular bound. In the case $z=z_*=6$ we also have $s_r\le1$ for **any** $r\ne0$ with $\operatorname{rank} Q_r\le2$. In fact [SixRow.seven](../SixRowBudget40.lean#L22) gives $|G_r|\le7$, so [one_test](../SixRowBudget40.lean#L39) applies.

Choose independent $x_1,\dots,x_k\in\ker Q_r$, $k=1$ or $2$, and evaluate $\mathcal W$ at the pairs $(r,x_j)$ simultaneously. Its image dimension $a_k$ satisfies

$$
4k-s_r\le a_k\le k+\rho-\dim\mathcal C.
\tag{3}
$$

Indeed the generators $\Psi(e_i)$ evaluate to $(m(r)_i x_jW_i)_j$. An annihilator tuple $(p_j)_j$ therefore gives a supported test $C=\sum_j p_j x_j$, with $p_j$ columns, since $\gamma_i(C)=\operatorname{tr}(W_i C)$. This assignment is injective by independence of the $x_j$. For the upper bound, $\mathcal P$ evaluates to zero and the diagonals have values in $(Kr)^k$. If the upper bound is attained, the evaluation kernel on $\mathcal W$ lies in $\mathcal C$ by rank-nullity. In particular $\Psi(e_i)\in\mathcal C$ for all $i\in G_r$ ([pair_cost](../SixRowPair40.lean#L39), [sharp](../PairSharp40.lean#L70)).

Choose a center $f\in S$ outside all spans of two coordinate functionals $u\mapsto m(u)_i$, possible by [pair_open](../PairFree39.lean#L25). For every $i$, [clean_cut](../ZeroClasses40.lean#L53) gives $0\ne v\in U_f$ with $m(v)_i=0$ and $s_v=0$.

**Suppose $t_*=5$.** By (2), $\rho\le26$. We have $\dim\mathcal C\ge23$, since two independent diagonals in $\mathcal P$ would give a surjection $Y\to V\oplus V$ by taking their two readings together. Indeed varying $x$ independently prescribes both scalar coefficients of $u$. We obtain $(u,0)$ and $(0,u)$ for each $u$, which together span $V\oplus V$ as $u$ varies. If $\ker Q_r$ contained a plane for a nonzero chart row $r$, (3) with $k=2$ would give $7\le a_2\le5$. Thus every such $Q_r$ has rank at least three and $\dim\mathcal C=24$. For some $0\ne r\in U_f$ the map $Q_r$ has nontrivial kernel, since a bilinear map $U_f\times V\to Y$ without zero divisors would require $\dim Y\ge3+4-1=6$ ([five_singular](../AfterSeven.lean#L22)). Now (3) gives

$$
3\le a_1\le1+26-24=3.
$$

Thus $s_r=1$ and every $\Psi(e_i)$ with $i\in G_r$ belongs to $\mathcal C$. Also every $v$ furnished by [clean_cut](../ZeroClasses40.lean#L53) has $Q_v$ injective, since otherwise $s_v=0$ would force $a_1\ge4$.

**Suppose $t_*=4$.** Now $\rho\le25$ by (2) and $\dim\mathcal C=20$. Indeed (1) gives rank at least two at each nonzero row, ruling out a nonzero diagonal in $\mathcal P$ since a surjection $Y\to V$ has zero kernel. For any $r\ne0$ with $s_r\le1$ and $\operatorname{rank} Q_r\le2$, (3) gives

$$
7\le a_2\le 2+25-20=7.
$$

Again $s_r=1$ and $\Psi(e_i)\in\mathcal C$ for all $i\in G_r$. In particular $Q_v$ has rank at least three whenever $s_v=0$.

In either equality case write $\Psi(e_i)(u,x)=R(Q(u,x))+(x\cdot s)u$ for $i\in G_r$. If $s\ne0$, taking $x\cdot s=1$ and varying $u$ with $m(u)_i=0$ gives $\operatorname{rank}R\ge3$. For the corresponding $v$ above, $Q_v(s^\perp)\subseteq\ker R$. Its dimension is at least three when $t_*=5$ and at least two when $t_*=4$, exceeding $t_*-3$. Hence $\Psi(e_i)\in\mathcal P$ for every $i\in G_r$.

### Why the supported test cannot exist

We give the common argument of [FiveMaps.no_support](../FiveMaps40.lean#L217) and [CleanRows.no_support](../FiveChart40.lean#L86). In both cases $\dim(Y/\operatorname{im} Q_r)\le2$. For every $i\in G_r$ we have a nonzero $R_i:Y\to V$ with

$$
R_i Q(u,x)=m(u)_i\,xW_i.
$$

Each $R_i$ kills $\operatorname{im} Q_r$. Write $\lambda_i(u)=m(u)_i$ and choose $v\in\ker\lambda_i$ outside the kernels of all distinct $\lambda_j$. This is possible because all $\lambda_j$ take value one at a common point, so distinct ones are nonproportional. Then $R_i$ also kills $\operatorname{im}Q_v$, so $Q_v$ modulo $\operatorname{im}Q_r$ has rank at most one. Otherwise those two images would span $Y$.

For every $j\in G_r$ with $\lambda_j\ne\lambda_i$, the map $x\mapsto xW_j$ vanishes on the kernel of this quotient map, since $R_j$ kills $\operatorname{im}Q_r$ and $\lambda_j(v)\ne0$. Thus the columns of all these $W_j$ lie in a common line. By [off_line](../ZeroSupport39.lean#L46), at most three indices of $G_r$ can have all their output columns in a given line. Hence for each $i\in G_r$ at most three indices in $G_r$ have a different functional.

Now take a nonzero supported test $C$, which exists since $s_r=1$. Write $\alpha_i(A)=\operatorname{tr}(U_iA)$ and let $p$ be a nonzero column of $C$. By cyclic multiplication $CB=\sum_i\beta_i(B)\gamma_i(C)U_i$, so $\operatorname{span}\{U_i:i\in G_r\}$ contains every $pu$ for $u$ a row. In particular $|G_r|\ge4$. The genericity lemma [on_axis](../OneAxis39.lean#L67) states that if this span contains $pV$ for $p\ne0$ and at most three indices of $G_r$ differ from $i\in G_r$ in their functional, then $p\in K(U_i\eta)$. Applying it to each $i$ shows that all $U_i\eta$ for $i\in G_r$ are proportional. Thus all $\lambda_i$ there are equal by normalization. But [small_class](../ZeroClasses40.lean#L32) bounds any set of identical functionals by three using the rectangular bound.

This contradiction excludes $t_*=5$. For $t_*=4$ it shows that every nonzero chart row has rank at least three. When $z=6$ this holds for every nonzero row, by the additional support bound above ([six_ranks](../SixRow40.lean#L50)).

## A fixed hyperplane and the last contradiction

It remains to handle $t_*=4$, $\rho\le25$. Write $L_b=\{u:Q(u,b)=0\}$ for $b\ne0$. For each $f\in S$ there is a $b$ with $\dim(L_b\cap U_f)\ge2$. Otherwise, since $z\le6$ and every nonzero row in $U_f$ has rank at least three, [no_first_on_free](../FreeLow40.lean#L37) gives $d=0$ on the corresponding normalized chart. This would force $\rho\ge26$ by [dual_twenty_six](../DualLarge40.lean#L49).

We explain why some $L_b$ has dimension at least three ([no_pencil](../NoPencil.lean#L63)). Suppose all have dimension at most two. Fix $f\in S$ and a plane $L_b\subset U_f$. By [chart_inj](../ChartInj.lean#L28), there is an $x\in U_f$ with $Q_x$ invertible. The lemma applies because all nonzero rows of this chart have rank at least three and $Q(-,b)$ vanishes on a plane without vanishing identically on $U_f$. Choose a plane $P\subset U_f$ through $x$. In the pencil of hyperplanes containing $P$, infinitely many have centers in $S$ by openness. Each contains an $L_{b'}$ of dimension two meeting $P$ in a line. There are only finitely many possible lines, since $\det Q_u$ on $P$ does not vanish identically. Each such line determines $Kb'$ by the rank bound and hence determines the hyperplane $P+L_{b'}$. This is impossible.

Fix $b$ with $\dim L_b\ge3$. No $U_f$ can lie in $L_b$, since then $Q$ on $U_f\times (V/Kb)$ would have no zero divisors in dimensions $3,3,4$. Thus $L=L_b$ is a hyperplane and $L\cap U_f$ is a plane for every center. If $z=6$, the global rank bound gives the same contradiction on $L\times(V/Kb)$, finishing [Data.five](../AtMostFive40.lean#L47).

Suppose finally $z=5$. Set

$$
B'=\{\beta(B):B\eta=0,\ bB=0\},\qquad \dim B'=9.
$$

Take independent $x,y\in L\cap U_f$. We invoke [Section.puncture](../FiveBlocked40.lean#L309) on this chart. Its hypotheses are the data and rectangular bound, $z=5$, $d>0$, projected response ranks at least three off zero, and a two-dimensional kernel of the projected response at $b$. Indeed $84\le d+5+78$ still gives $d>0$, and $Z_f=Z_*$ identifies the projected kernel at $b$ with $L\cap U_f$. It gives $\dim(m(x)B_0+m(y)B_0)\le16$, and every pair $p,q\in B_0$ with $m(y)p=m(x)q$ belongs to $B'\times B'$. These statements survive undoing the chart scaling, which divides both products by the same unit. The pairs therefore have dimension at least $24-16=8$. Projection onto $p$ is injective by the absence of zero divisors. Consequently

$$
S_y:B'\longrightarrow K^I/m(x)B',\qquad
p\longmapsto m(y)p\bmod m(x)B'
$$

has rank at most one ([section_step](../FiveBlocked40.lean#L376)).

Keeping $x$ fixed, perturb $f$ along a line to choose $g\in S$ with $g(x)=0$ and $g(y)\ne0$. Take $v\in L\cap U_g$ independent of $x$. Then $x,y,v$ span $L$. For some $\lambda\ne0$, $f+\lambda g\in S$, and its kernel contains $x$ and $y+tv$ with $t=-\lambda g(y)/f(v)\ne0$. Thus $S_y,S_v,S_y+tS_v$ all have rank at most one.

If $\ker S_y\subseteq\ker S_v$, put $D'=\ker S_y$. Then $m(L)D'\subseteq m(x)B'$ has dimension at most nine, while product growth gives at least $\dim D'+2\ge10$. Otherwise a vector in $\ker S_y$ outside $\ker S_v$ shows that $S_v$ and $S_y+tS_v$ have the same image line. This line also contains the image of $S_y$. Hence $\dim m(L)B'\le9+1$, again contradicting growth by at least two. This is the contradiction of [impossible_pencil](../FiveBlocked40.lean#L572). It excludes the last case of dimension five and proves [all_four](../AtMostFour40.lean#L41).

---

Continue to [Chapter 5. Four words force three full column maps](four.md).
