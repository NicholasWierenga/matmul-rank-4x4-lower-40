# The small second conductors

[Contents](README.md) · [Previous chapter](ranks.md) · [Next chapter](three.md) · [PDF](rank40.pdf)

Assume the lower bound of $33$ for $\langle3,4,4\rangle$ and a length-$39$ formula $a$ with nonzero terms over the uncountable algebraically closed field $K$ of characteristic zero. We use the prepared data at $\eta$ from [the reduction](../ReductionForty.lean#L49). Write $a_0$ for the formula after its first rescaling. On a nonempty open set $S$ of normals $f$, the restricted second conductor has constant dimension $z\le 3$. We will show that $z=3$ and retain a family of charts for that case.

Here and below, *open* means [open along lines](../OpenLine.lean#L14). From each point in the set, in each direction, only finitely many parameter values leave the set. Two nonempty open sets meet by considering a line joining points of the two sets. We call a family dense if it meets every nonempty open set.

## The projected matrices and the choice of chart

Use the dot product to identify rows and columns, writing $xy^{\mathsf T}$ for the matrix with entries $x_i y_j$. Put $V=K^4$, $U=\ker f$, and choose a $3\times4$ matrix $J$ with $\ker J=Kf$ and a right inverse $R$. Thus $u\mapsto u^{\mathsf T}J$ identifies $K^3$ with the rows in $U$. Denote the three coefficient matrices of term $i$ by $U_i,V_i,W_i$, respectively. For the normalization in use, set

$$
\begin{aligned}
m(x)&=\alpha(\eta x^{\mathsf T}), & M_*&=m(V), & M&=m(U),\\
D_*&=(N:M_*), & E_*&=M_*D_*, & Z_*&=(B_0:M_*),\\
D&=(N:M), & E&=MD, & Z&=(B_0:M).
\end{aligned}
$$

Here $N=\operatorname{im}\gamma$ and $B_0=\{\beta(B):B\eta=0\}$. Write $d,e,z$ and $d_*,e_*,z_*$ for the dimensions of $D,E,Z$ and $D_*,E_*,Z_*$, respectively. In particular $D_*\subseteq D$ and $Z_*\subseteq Z$. We also project the decoded matrices. Put

$$
P_*=\gamma^{-1}(E_*),\qquad P_f=J\gamma^{-1}(E),\qquad
b=\dim P_f,\qquad q=\dim(MB_0).
$$

The map $\gamma$ is injective, so $\dim P_*=e_*$, and we only know $b\le e$ from the definition of $P_f$. For $w\in D$ define

$$
Y_w(u)=J\gamma^{-1}\big(m(J^{\mathsf T}u)w\big)\in P_f .
$$

As $w$ and $u$ vary, the [values span](../Projected.lean#L108) $P_f$ and $v^{\mathsf T}Y_w(u)=u^{\mathsf T}Y_w(v)$ by [reciprocity](../Projected.lean#L120). The rank we need is that of the linear map $Y_w$ on $K^3$.

A rescaling by a vector $c$ of units replaces $(\alpha,\beta,\gamma)$ by $(c^{-1}\alpha,\beta,c\gamma)$ coordinatewise. It sends a first conductor word $w$ to $c^2w$, a second conductor word $w'$ to $cw'$, and leaves the decoded matrices unchanged. This applies both to the passage from $a$ to $a_0$ and to the further, $f$-dependent rescaling that puts $\mathbf 1$ in $M$. See [projected_dimension](../RescaledCenter.lean#L42), [phys_scale](../ScaleFirst40.lean#L71) and [raw_scale](../SheetBase40.lean#L30).

To specify the generic conditions, write

$$
\mathcal W=\operatorname{span}\{X\mapsto V_i X U_i\eta:i\in I\},\qquad
\mathcal W_J=\{T\mapsto Q(TJ):Q\in\mathcal W\},
$$

where $X$ is $4\times4$ and $T$ is $4\times3$. Rescaling preserves $\mathcal W$. We use the [prepared center conditions](../Centers.lean#L15) from the [window](../Window.lean#L15), including [Ready](../Ready.lean#L22) and [safeAmple](../AmpleReady.lean#L15). In particular $W_i f\ne0$ for all $i$, multiplication on $M_*\times B_0$ has no zero divisors, and $J$ is injective on every proper span of a subset of the points $U_i\eta$. The ample support test says that if the points of a subset outside each hyperplane span at least three dimensions, at most six of their projections suffice to [detect identities](../Conic.lean#L18) of the form $\ell_1\ell_2=\ell_3\ell_4$ between products of linear forms.

A [good chart](../SmallChart40.lean#L35) uses such a center and its normalization, has $|I|=39$ and $\dim Z=z$, and satisfies two additional conditions.

* The space of $X$ satisfying $Xf=0$ and $Q(X)\in K\eta$ for all $Q\in\mathcal W$ has dimension at most one.
* If $e_*\ge5$, then $fs^{\mathsf T}\in P_*$ implies $s=0$. Equivalently $J$ acts injectively on $P_*$ in that range.

**Dense chart lemma.** Assume [FullAtMost](../DataOnOpen40.lean#L65) with bound three, meaning that for every formula on $I$ with nonzero terms there is a nonempty open set of columns on which its full second conductor has dimension at most three. Assume that $\eta$ is free over the entries of the first two coefficient lists of the twice rotated formula $a^{(2)}=(\gamma,\alpha,\beta)$. Freedom over a set means that each prescribed derivative of the vector can be realized by a derivation of $K$ over $\mathbb Q$ killing that set. Given [Data](../Setup39.lean#L62) for $(a_0,\eta,S,z)$ with $z\le3$, for **every** nonempty open $T\subseteq V$ there are $f\in S\cap T$, a further rescaling and $J,R$ giving a good chart with

$$
\operatorname{rank}Y_w\ge2\qquad(0\ne w\in D).
\tag{1}
$$

This is [dense_good](../NoPlane40.lean#L64), with conclusion [DenseGood](../NoPlane40.lean#L24). One may also require $f$ to be free over any given finite set of constants by [free_good](../LowFreedom40.lean#L27).

## Why the rotation excludes a two-dimensional kernel

We will choose $f$ in the open set given by the uniform bound for $a^{(2)}$. For this formula denote the full second conductor by $Z'$ and define $B_h(s)$ for $h\in Z'$ by

$$
\alpha(B_h(s))=\gamma(fs^{\mathsf T})h,\qquad B_h(s)f=0.
$$

Besides $\dim Z'\le3$ we need

$$
\dim\mathcal R\le5,\qquad
\mathcal R=\operatorname{span}\{h\mapsto r^{\mathsf T}B_h(s):r,s\in V\}.
\tag{2}
$$

Indeed [data_open](../DataOnOpen40.lean#L17) supplies another nonempty open set where the rotated formula can be prepared. For any prepared length-$39$ formula the span of these full responses has dimension at most five by [full_five](../FullFive39.lean#L101). The bound transfers back by [response_scale](../EndpointScale40.lean#L39).

Intersect these two open sets with $S$, $T$ and the nonempty open sets for the two extra chart conditions, supplied by [wideRows_live](../RowSpan40.lean#L27) and [normal_live](../SmallChart40.lean#L29). Choose $f$ there [freely](../Differentials40.lean#L80) over the specified constants, the entries of $\gamma,\alpha$ and the coordinates of $\eta$. The center normalization preserves both extra conditions.

Suppose (1) fails for $0\ne w\in D$. Choose independent $u,v\in\ker Y_w$ and put $x=J^{\mathsf T}u$, $y=J^{\mathsf T}v$, also independent. The cyclic lifting lemma [rotate_endpoint](../CyclicEndpoint40.lean#L92) gives a **single** $h\in Z'$ and $s,t\in V$ such that

$$
B_h(s)=\eta x^{\mathsf T},\qquad B_h(t)=\eta y^{\mathsf T}.
\tag{3}
$$

Here is the key passage from a projected first word to a full second word. Work temporarily in the chart normalization. For a ready chart of length $39$ with $\ker J=Kf$, $z\le3$, and $w,u,v$ as above, [puncture](../PuncturedLift40.lean#L106) gives one index $i$ such that for every $r\in V$ there is $X_r$ with $X_rf=0$ and

$$
w_j\alpha(X_r)_j=\gamma(fr^{\mathsf T})_j\qquad(j\ne i).
$$

For any two arguments $r,l$, the difference $\gamma(fr^{\mathsf T})\alpha(X_l)-\gamma(fl^{\mathsf T})\alpha(X_r)$ is supported at $i$. Decoding by the output matrices of the rotated formula gives zero since both $X_lf$ and $X_rf$ vanish. The output matrix at $i$ is nonzero, so the difference vanishes everywhere. Choose $l$ with $\gamma(fl^{\mathsf T})$ nowhere zero, possible since each $W_jf\ne0$. Dividing gives a common word $h=\alpha(X_l)/\gamma(fl^{\mathsf T})$ for every $r$ and every admissible $X_r$. In particular $Y_w(u)=0$ means the decoded matrix before projection is $fs^{\mathsf T}$ for some $s$. Hence $X_s=\eta x^{\mathsf T}$ is admissible, and likewise for $v$. This proves (3) in the chart normalization. Undoing each rescaling by $c$ multiplies the rotated word by $c^2$ and preserves (3), by [unscale_rotated](../EndpointScale40.lean#L14).

We can now differentiate (3) while fixing $f,\gamma,\alpha$ and prescribing $\eta'=p$ arbitrarily. Indeed the freedom of $f$ permits correcting any derivative of $f$ without changing $\eta'$. Differentiating the defining equations of $B_h$ shows $h'\in Z'$ and gives

$$
B_{h'}(s)+B_h(s')=p x^{\mathsf T}+\eta(x')^{\mathsf T},\qquad
B_{h'}(t)+B_h(t')=p y^{\mathsf T}+\eta(y')^{\mathsf T}.
\tag{4}
$$

See [movable_of_free](../WordDerivation40.lean#L94). Let $A=B_h(V)$ and reduce both equations modulo $A+\eta V^{\mathsf T}$. The map $p\mapsto(px^{\mathsf T},py^{\mathsf T})$ in this quotient has rank at most two, since its image lies in the image of $h'\mapsto(B_{h'}(s),B_{h'}(t))$, which kills $0\ne h$ in a space of dimension at most three. Choose $p$ in the kernel outside $K\eta$. Then $A$ contains $\eta x^{\mathsf T},\eta y^{\mathsf T}$ and two matrices congruent to $px^{\mathsf T},py^{\mathsf T}$ modulo $\eta V^{\mathsf T}$. These four are independent, so they span $A$. Every column in $A$ lies in $\langle\eta,p\rangle$.

Now map $(r,l)\in p^\perp\oplus p^\perp$ into $\mathcal R$ by $k\mapsto r^{\mathsf T}B_k(s)+l^{\mathsf T}B_k(t)$. For a kernel pair, evaluation at $h$ forces $r,l$ to annihilate $\eta$, hence all columns of $A$. Apply them to (4) with arbitrary new velocity $p'$ and add. Evaluation at $h'$ makes the sum zero, giving $(r\cdot p')x+(l\cdot p')y=0$. Since $x,y$ are independent and $p'$ is arbitrary, $r=l=0$. The injection gives six dimensions in (2), a contradiction. This proves (1), following [double_lower](../DoubleRestriction40.lean#L136).

## From positivity to the first conductor bound

Use (1) on the open set where restriction $\mathcal W\to\mathcal W_J$ has maximum rank. We may also impose the same maximality after adjoining all maps $X\mapsto\operatorname{tr}(CX)\theta$, $C\in K^{4\times4}$, for $\theta$ in a nonempty open set. Together with the inherited conditions on $\eta$, these give a [refined chart](../Refined40.lean#L883) by [choose_refined](../Refined40.lean#L888). In particular, no plane in $\eta^\perp$ meets every left kernel of $V_i$ nontrivially, and $\eta$ maximizes the dimension of $\langle U_i\eta:i\in G\rangle$ for each $G\subseteq I$.

For such charts the basic estimates are

$$
d+z\ge6,\qquad q+d\le23+d_*,\qquad
\dim\mathcal W_J\le12+q,\qquad 11+8b\le3q .
\tag{5}
$$

These are [projected_budget](../ExtraProduct40.lean#L56), [extra_product](../ExtraProduct40.lean#L39), [chart_upper](../ProjectedCost.lean#L59) and [row_bound](../SmallChart40.lean#L101). For the first inequality write $M=\langle\mathbf1,m_1,m_2\rangle$ and $L=B_0^\perp/N$, of dimension $39-12-16=11$. Its dual is $N^\perp/B_0$. The maps

$$
N\longrightarrow L^2,\quad x\longmapsto(m_1x,m_2x),\qquad
B_0\longrightarrow (L^*)^2,\quad y\longmapsto(m_2y,-m_1y)
$$

are understood modulo the corresponding subspaces. Their kernels are $D$ and $Z$, since $\mathbf1\in M$. Their images are orthogonal by commutativity, so $(16-d)+(12-z)\le22$.

For the second inequality take a fourth multiplier $m_0$ completing $M$ to $M_*$. The map $D\to K^I/N$, $w\mapsto m_0w\bmod N$, has kernel $D_*$. The space $N+m_0D$ is orthogonal to $MB_0$ since $M_*N\perp B_0$ and $MD\subseteq N$. Hence $16+d-d_*+q\le39$.

For the third inequality, combinations of the generating contractions with coefficient vector in $(MB_0)^\perp$ have image in $K\eta$ by [orth3_eval](../ProjectedCost.lean#L18), so contribute at most $12$ dimensions. For the last, restrict the maps in $\mathcal W_J$ to the trace annihilator of $P_f$ and reduce outputs modulo $K\eta$. This kills a subspace of dimension at least $12+3b$, from [all maps with output in the line](../ProjectedDimension.lean#L40) and [all output directions over $P_f$](../ProjectedDimension.lean#L86). The surviving maps have common kernel of dimension at most one by the first extra chart condition, since $T\mapsto TJ$ is injective and $TJf=0$. Comparing domain and output dimensions gives

$$
12-b-1\le3(\dim\mathcal W_J-12-3b),
$$

which yields the last inequality using the third.

Suppose $d\ge5$. The [at_five estimates](../SmallChart40.lean#L111) for good charts give $d_*\le3$, $e_*\le6$, $b\le6$ and $q+d\le26$. In fact $q\ge20$. Otherwise (5) gives $b\le5$ and $\dim\mathcal W_J\le31$. By [vanish_two](../EvaluationBound.lean#L119) there is a nonzero row $u$ with

$$
26+3\dim\ker(X\mapsto u^{\mathsf T}X\text{ on }P_f)\le\dim\mathcal W_J.
$$

The kernel has dimension at most one. Symmetry and (1) then make $w\mapsto Y_w(u)$ injective, since a word in its kernel would have image in that evaluation kernel. The strict version [rank_gap](../YGap.lean#L40) gives $d<b$ under these hypotheses, using $\mathbf1\in M$ and algebraic closure. This contradicts $5\le d$.

If $d\ge6$, necessarily $q=20$, $d=6$ and $d_*=3$. Then [first_cap](../FirstProduct40.lean#L72) gives $e_*\ge6$, so $e_*=6$. The six-dimensional $JP_*$ contributes every map $T\mapsto\operatorname{tr}(CT)\theta$ with $C\in JP_*$ and $\theta\in V$ to $\mathcal W_J$ by [star_directions](../SmallChart40.lean#L63). Since $\dim\mathcal W_J\le32$, maximality and the plane avoidance condition give $\dim\ker(\mathcal W\to\mathcal W_J)\le4$ by [kernel_four](../KernelLift40.lean#L85). But [full_lower](../ZeroDimension40.lean#L15) gives

$$
109=61+8e_*\le3\dim\mathcal W\le3(32+4)=108 .
$$

Thus $d\le5$ and (5) yields [positivity](../ExcludeZero40.lean#L30), $z\ge1$.

We next use the additional assumption [Polar.Generic](../Polar40.lean#L21) on $\eta$, which makes the directions of $V_i^{-1}\eta$ distinguish projectively different invertible second factors. If $d=5$, [high_five_profile](../Refined40.lean#L1446) leaves two cases. The first has $q=20$ and $b=6$, excluded by [no_six](../Refined40.lean#L903), which gives $b\le5$ for a refined chart with $q\le20$. The second has $q=21$, $d_*=3$, $e_*=6$ and $b\le6$. Since [star_projection](../Refined40.lean#L914) gives $b\ge d_*+3$ when $d_*\ge2$, the remaining possibility is

$$
(d_*,e_*,b)=(3,6,6).
$$

The contradiction uses the [symmetric prolongation](../Prolong40.lean#L13)

$$
\mathcal P=\{F\in\operatorname{Hom}(V,P_*):
         u^{\mathsf T}F(v)=v^{\mathsf T}F(u)\text{ for all }u,v\}.
$$

We invoke two technical estimates, with their detailed proofs in the linked declarations. For a refined chart with this triple and $q\le22$, [prolong_three](../MomentThree40.lean#L258) gives $\dim\mathcal P\le6$. In the other direction, [seven_lifts](../SevenLifts40.lean#L32) uses the prepared data, polar genericity, $z\ge1$ and $(d_*,e_*)=(3,6)$ to give $\dim\mathcal P\ge7$. Both estimates use the rectangular bound. To see the numerical source of seven, let

$$
\rho(x)(h)=\sum_i x_i(U_i\eta)(h^{\mathsf T}V_i)\pmod {P_*},
\qquad h\in\eta^\perp.
$$

Let $\lambda$ be the codimension in $\operatorname{Hom}(V,\operatorname{im}\rho)$ of the image of $x\mapsto[u\mapsto\rho(m(u)x)]$. Under the stated hypotheses [delta_three](../SevenLifts40.lean#L23) and [space_bound](../SecondAll40.lean#L351) give

$$
3\le\lambda,\qquad \lambda+12e_*\le53+d_*+3\dim\mathcal P.
$$

Thus $3\dim\mathcal P\ge3+72-53-3=19$. Since $P_*$ is unchanged by the center normalization, both estimates concern the same space. This proves [no_five](../NoFive40.lean#L30), namely $d\le4$ for a refined chart with $z\ge1$. At $z=1$, (5) requires $d\ge5$, as in [Refined.one](../Refined40.lean#L950).

## The five-dimensional space when the second conductor has dimension two

Suppose $z=2$. Now $d=4$. The bound [first_three](../FirstThree40.lean#L541) gives $d_*\le3$. If equality held, [Refined.four](../Refined40.lean#L958) would give $(d_*,e_*,b)=(3,6,6)$ with $q\le22$, already excluded. Thus $d_*\le2$, $q\le19+d_*$ by (5), and $e_*\le6$ by the [star bound](../SmallChart40.lean#L105), which gives $11+8e_*\le3q$ whenever $e_*\ge5$.

Let $H_f$ be the span of the maps $x\mapsto B^{(f)}_w(x)y$ on $U$, where $\beta(B^{(f)}_w(x))=m(x)w$, $w\in Z$, $y\in V$. These [projected column maps](../FourReadings.lean#L20) use words in $Z$, which need not belong to $Z_*$. Three further results apply in this case.

* On a nonempty open subset of $S$ we have $\dim H_f\ge2$ by [two_maps](../PhysicalPencil40.lean#L237).
* For the prepared data with $z=2$, polar genericity and the dense chart lemma, [no_first_six](../TwoReduction40.lean#L425) excludes $e_*=6$.
* If $\dim H_f\ge2$ throughout the chosen open set and $(d_*,e_*)=(2,5)$, [no_two_star](../CubicTwoStar40.lean#L15) excludes a kernel of dimension at most $15$ for the full dual test $x\mapsto[u\mapsto\sum_i x_i m(u)_iW_i]$. But [small_dual](../DualFirst40.lean#L17) gives precisely this upper bound in a ready chart with $d\le4$. The factors in $m(u)_iW_i$ rescale inversely, so the test is unchanged.

All three statements use the rectangular bound. For the application of [no_two_star](../CubicTwoStar40.lean#L15) we restrict $S$ to the open set given by [two_maps](../PhysicalPencil40.lean#L237), preserving the prepared data. Since $d_*=2$ would imply $e_*\ge5$ by [first_cap](../FirstProduct40.lean#L72), we obtain $d_*\le1$. Hence $q\le20$ and [Refined.four](../Refined40.lean#L958) gives $b=5$.

Call a refined chart with $z=2$, $d_*\le1$, $q\le20$, $d=4$, $b=5$ and $\dim H_f\ge2$ a [low chart](../TwoReduction40.lean#L431). Intersecting the extra open conditions with those of the free version of the dense chart lemma gives [free_low](../LowFreedom40.lean#L80). For every finite set of constants and every nonempty open $T$, there is a low chart at $f\in S\cap T$ free over those constants. For such charts every nonzero row evaluates $P_f$ with rank at least three, and some row evaluates it onto $V$ by [eval_three](../LowEval40.lean#L19) and [onto](../LowEval40.lean#L28).

## A common lift for a dense family of charts

Write $F_v=\{vs^{\mathsf T}:s\in V\}$ for either a three- or four-component column $v$. At a low chart put

$$
S_f=\gamma^{-1}(E)+F_f=\{X:JX\in P_f\}.
$$

The equality follows from $\ker(X\mapsto JX)=F_f$. This [nine-dimensional space](../SheetBase40.lean#L133) is intrinsic to $f$ and $\eta$. In particular, derivations fixing them and the entries of $a_0$ preserve $S_f$ by [preserve](../Sheet40.lean#L27). This also follows by constructing the spaces by linear equations and spans over the field generated by the fixed entries.

Fix a low chart at $f$ free over those entries and the coordinates of $\eta$. Use the following compatibility results for a second low chart with normal $g$. Put $\mu=Jg$. There is a nonempty open set of nonzero $\mu$ such that

$$
\begin{aligned}
JS_g&\subseteq P_f+F_\mu,\qquad P_f\cap F_\mu=0,\\
(\forall u\in K^3,\ us^{\mathsf T}&\in P_f+F_\mu)\ \Longrightarrow\ s=0 .
\end{aligned}
\tag{6}
$$

These assertions are [incident_open](../Incident40.lean#L45), [inclusion](../Incident40.lean#L85), [no_pure](../Incident40.lean#L141) and [no_fibre](../Incident40.lean#L127). The dimension count behind the inclusion takes place on the two common rows. On this open set, restriction to $\mu^\perp$ is injective on $P_f$. Both restrictions satisfy at least three independent linear equations in the eight-dimensional space of pairs of rows, from the column maps on their common plane. The five-dimensional image of $P_f$ therefore exhausts the solutions.

Take $g$ also free over the fixed constants and the coordinates of $f$. Such $g$ can meet any prescribed nonempty open condition in $V$ and simultaneously any nonempty open condition on $Jg$ by surjectivity of $J$ and [nearby_on](../Overlap40.lean#L107). We can vary $f$ arbitrarily while keeping $g$ fixed. If $fs^{\mathsf T}\in S_g$, differentiate with $f'=Ru$ and multiply by $J$. This gives $us^{\mathsf T}\in JS_g$ for every $u$, so (6) implies $s=0$. Consequently $JS_g$ has dimension nine, giving equality in the first inclusion of (6). Thus for any $X\in S_f$ there is $s_g$ with $X-fs_g^{\mathsf T}\in S_g$.

To see why one row works for all these $g$, choose derivations $\delta_u$ linearly in $u$ fixing the constants and giving $\delta_u f=Ru$. Set $A(u)=J\delta_u X$. The chosen derivations need not fix $g$. For each $u$ subtract a derivation with the same prescribed values that also fixes $g$. The difference preserves $S_f$, while the latter derivation sends $X-fs_g^{\mathsf T}$ into $S_g$. This gives [derivative_match](../Overlap40.lean#L150),

$$
A(u)-us_g^{\mathsf T}\in P_f+F_\mu\quad\text{for all }u.
$$

At $u=\mu$ it follows that $A(\mu)-\mu t^{\mathsf T}\in P_f$ for some $t$ depending on $\mu$. The [common_row lemma](../CommonDirection40.lean#L152) says that for a low chart under the rectangular bound, if a linear $A$ admits such a representation on a dense set of arguments, then there is one $s$ with $A(u)-us^{\mathsf T}\in P_f$ for every $u$. Subtraction and (6) imply $s=s_g$ for every chosen $g$.

Let $C$ be the intersection of $S_f$ with all these $S_g$. We have proved $JC=P_f$ since every $X\in S_f$ has a representative $X-fs^{\mathsf T}\in C$. Also $C\cap F_f=0$, so $\dim C=5$. For every chosen $g$, $C\cap F_g=0$ by $P_f\cap F_\mu=0$ and $\mu\ne0$. For the chart $L$ at $g$, we have $LC\subseteq P_g$ with both spaces five-dimensional. Therefore $LC=P_g$ on a dense family of low charts. This is the fixed lift in [lift_five](../CommonLift40.lean#L131).

## Two incompatible ranks for a row of the lift

First, every nonzero row $v$ must satisfy

$$
\dim\ker(X\mapsto v^{\mathsf T}X\text{ on } C)\le2.
\tag{7}
$$

Enlarge $\mathcal W$ by adjoining $X\mapsto\operatorname{tr}(AX)\theta$ for $A\in C$ and $\theta\in V$. In each chart of the dense family, the restriction of this enlarged space is still $\mathcal W_J$, since $JC=P_f$ and all maps $T\mapsto\operatorname{tr}(AT)\theta$ for $A\in P_f$ already occur there by [all_directions](../ProjectedDimension.lean#L86). Its dimension is at most $12+20=32$ by [generic_bound](../LowLift40.lean#L63). This bound holds in **every** chart by [special_bound](../LowLift40.lean#L134). Indeed, for a $3\times4$ matrix $B$ choose $0\ne x\in\ker B$ and $r$ with $r\cdot x=1$. The matrix

$$
B(g)=(r\cdot g)B-(Bg)r^{\mathsf T}
$$

equals $B$ at $x$ and kills $g$. A restriction rank greater than $32$ at $x$ persists on a nonempty open set of $g$ by a minor. But $B(g)$ factors through any chart with kernel $Kg$, contradicting the dense bound.

There is a row evaluating $C$ onto $V$ by the surjectivity on a low chart. This row leaves just a line in its kernel. Pick another row detecting the line and extend these two rows together with $v$ to a three-dimensional row space. For its chart $J$, the map $C\to JC$ is injective and $v^{\mathsf T}=u^{\mathsf T}J$. Evaluation of restricted contractions on inputs $tu^{\mathsf T}$ gives all $16$ dimensions of $\operatorname{End}(V)$ by [all_rows](../PhysicalRow40.lean#L25). In its kernel are the maps $T\mapsto\operatorname{tr}(AT)\eta$ for all $3\times4$ matrices $A$ with $u^{\mathsf T}A=0$, giving eight dimensions by [all_separated](../ProjectedDimension.lean#L40). For $A$ also in $JC$ we have all output directions, adding three dimensions per independent such $A$. If $k$ is the kernel dimension in (7), this gives $16+8+3k\le32$, as in [rows_cap](../LowLift40.lean#L152).

We finish by producing a row violating (7). Choose a low chart with $JC=P_f$ for which the map below has maximum rank as $f$ varies. Its domain is $\operatorname{End}(V)$.

$$
D\longmapsto\big(f\wedge\omega_{D,X}\big)_{X\in C},\qquad
\omega_{D,X}(r,s)=D(r^{\mathsf T}X)\cdot s-D(s^{\mathsf T}X)\cdot r.
$$

The maximal-rank condition on the wedge holds on a nonempty open set of normals by [some_generic](../LiftSix40.lean#L45). The dense lifting family meets this set. Write $O_v X=v^{\mathsf T}X$ and $L_u X=(u^{\mathsf T}J)X$ on $C$. By [strong](../StrongLow40.lean#L499) we may choose $p$ with $L_p$ onto, $\ker L_p=Kk$ and $\operatorname{rank}(u\mapsto L_u k)\ge2$.

In this argument a symmetrizer is a linear map $D:K^3\to V$ with $L_u X\cdot Dv=L_v X\cdot Du$ for all $u,v,X$. Their space has dimension at least two by [big_sym](../LowInjection40.lean#L14). Since every nonzero row has evaluation rank at least three and $L_p$ is onto, [select_pair](../LowFive40.lean#L85) yields symmetrizers $D_1,D_2$ with independent $d_i=D_i p$, whose images together span $V$, and with

$$
d_2\in\operatorname{im}D_1\qquad\text{or}\qquad
\operatorname{im}D_2=Kd_2 .
$$

There are endomorphisms $A_u$ of $C$, linear in $u$, satisfying $A_p=1$ and $L_u A_v=L_v A_u$. Indeed, complete $p$ to a basis $p,a,b'$ and first lift $L_a,L_{b'}$ through $L_p$. The discrepancy $L_a A_{b'}-L_{b'} A_a$ takes values in the common annihilator of $d_1,d_2$ by symmetry. This plane is spanned by $L_a k,L_{b'} k$ by the rank condition. Corrections to the lifts along $k$ therefore cancel the discrepancy, proving [operators](../LowOperators40.lean#L87).

The key step is to extend symmetry from $U$ to all of $V$. We claim, as in [extend_symmetry](../LowFive40.lean#L225), that

$$
O_v X\cdot D_i u=O_v(A_u X)\cdot d_i
\qquad(v\in V).
\tag{8}
$$

To see this, put $j(u)=J^{\mathsf T}u$ and $B=RD_i^{\mathsf T}$. Then $Bz\cdot j(u)=z\cdot D_i u$, so $\omega_{B,X}$ vanishes on $U\times U$ and $f\wedge\omega_{B,X}=0$. Fix $u$ and choose a functional $g$ annihilating $j(p),j(u)$ with $g(j(y))=1$ for some $y$. By maximal rank there exists $B'$ with

$$
f\wedge\omega_{B',X}=g\wedge\omega_{B,X}\qquad(X\in C).
$$

Indeed the first variation in direction $g$ sends the kernel of the wedge map into its image. This follows by expanding the minors one size above the rank in bases adapted to the kernel and image, as used in [variation](../LowFive40.lean#L186).

Evaluation on $(r,j(p),j(u))$ with $f(r)=1$ gives $\omega_{B',A_yX}(j(p),j(u))=0$. Expanding this identity and using $L_pA_y=L_y$ and $L_uA_y=L_yA_u$ yields

$$
\omega_{B',X}(j(u),j(y))=\omega_{B',A_uX}(j(p),j(y)).
$$

Now apply the wedge equation on $(v,j(u),j(y))$ for $X$ and $(v,j(p),j(y))$ for $A_uX$. The left sides agree, so $\omega_{B,X}(v,j(u))=\omega_{B,A_uX}(v,j(p))$. The terms pairing with $v$ cancel by $L_pA_u=L_u$, proving (8).

Since $L_p A_u=L_u$, the commutator of $A_a,A_{b'}$ has image in $Kk$. The characteristic-zero [orbit lemma](../LowComm40.lean#L146) gives an invariant subspace $Y$ containing $k$ on which they commute. Every invariant subspace containing $k$ has dimension at least three, since its $L_p$-image contains all $L_u k$. Within $Y$ any invariant subspace of dimension at least three contains an invariant three-space by simultaneous triangularization.

If $d_2=D_1u$, choose such a three-space $W\subseteq Y$. There is $v\ne0$ with $O_v X\cdot d_1=0$ on $W$ by three linear conditions in four variables. Equation (8) and invariance give vanishing against $d_2$ as well. Applying (8) again shows $O_vW=0$ since the images of the symmetrizers span $V$.

If $\operatorname{im}D_2=Kd_2$, let $Y_0=\{X\in Y:L_p X\cdot d_2=0\}$. It contains $k$, is invariant by symmetry and satisfies $O_v X\cdot d_2=0$ there for every $v\in U$. If $\dim Y_0=3$, choose $0\ne v\in U$ killing the $d_1$ component on $Y_0$. Only two conditions are needed, since $L_u k\cdot d_1=0$ for all $u$. If $\dim Y_0\ge4$, imposing vanishing against $d_2$ for all $v\in V$ costs at most one more dimension, and the resulting space is invariant by (8). Take an invariant three-space in it and choose $v\ne0$ killing its $d_1$ component as before. In either case (8) again forces a kernel of dimension at least three.

This is the contradiction of [loss](../LowLoss40.lean#L148) and [no_fixed_five](../LowFive40.lean#L349). It excludes $z=2$. Only $z=3$ remains, with the dense family satisfying (1) available for both cases $z_*=0$ and $z_*>0$.

---

Continue to [Chapter 11. The three-dimensional case](three.md).
