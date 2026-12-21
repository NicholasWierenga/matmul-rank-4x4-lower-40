# Four projected words force three full column maps

[Contents](README.md) · [Previous chapter](large.md) · [Next chapter](one.md) · [PDF](rank40.pdf)

Work over the uncountable algebraically closed field $K$ of characteristic zero, with $V=K^4$ identified with its dual by the dot product. Assume the [length-$39$ hypotheses](../Setup39.lean#L62) with $z=4$ and the rectangular bound $R(3,4,4)\ge 33$. We prove

$$
Z_f=Z_* \quad(f\in S),\qquad z_*=4,\qquad t_*=3.
$$

The first assertion is a rigidity statement. If $m(u)y$ lies in $B_0$ for three rows $u$ spanning an admissible hyperplane, it lies in $B_0$ for every row. We then study the operators obtained by reading columns of these products.

## The two tests for extension

Keep the normalization at $\eta$ fixed. Write $m_\theta(u)=\alpha(\theta u)$, with $\theta u$ an outer product, and $m=m_\eta$. For $f\in S$ write $U_f=\ker f$ and $Z_f=(B_0:m(U_f))$. By the [window hypothesis](../Window.lean#L15), $S$ is nonempty and open along lines. Each $f\in S$ is nonzero and $\dim Z_f=4$. Here openness means that a line through a point of $S$ stays in $S$ except for finitely many parameters. When a chart uses a further rescaling $m\mapsto c^{-1}m$, the corresponding words change by $y\mapsto cy$. The products $m(u)y$ and their matrix realizations stay fixed, as in [compare_realize](../FullSecond.lean#L90).

We use $1\in M_*$ and the [absence of zero divisors](../Direction.lean#L140) between $M_*$ and $B_0$. Let $\lambda$ be the fixed linear left inverse of $\beta$ used in the construction. Put

$$
B_y(u)=\lambda(m(u)y),\qquad
H_f=\operatorname{span}\{u\mapsto B_y(u)b\ \text{on }U_f:y\in Z_f,\ b\in V\}.
$$

On this domain $\beta(B_y(u))=m(u)y$ and $B_y(u)\eta=0$. Using $Z_*$ and $V$ instead gives $H$, so $H|_{U_f}\subseteq H_f$. Write $T_h$ for the operator indexed by $h\in H$.

First consider $\Delta(y)(u)=[m(u)y]$ in $K^I/B_0$. Its kernel is $Z_*$. For $y\in Z_f$, $\Delta(y)$ vanishes on $U_f$, hence has the form $u\mapsto f(u)q$. For the second test use the [output map](../DualSpan.lean#L18) $\Gamma(w)=\sum_i w_i W_i$, with $\Gamma(\alpha(A)\beta(B))=BA$. Define

$$
\Phi(y)(u)=\Gamma(m(u)y),\qquad
\Phi_f(y)=\Phi(y)|_{U_f},\qquad \mathcal W=\operatorname{im}\Phi.
$$

Thus $B_0\subseteq\ker\Phi$ and $\dim\mathcal W\le39-12=27$. For $y\in Z_f$, $v\in V$ and $u\in U_f$,

$$
\Phi(m(v)y)(u)=\Gamma(m(v)\beta(B_y(u)))=(B_y(u)\eta)v=0.
$$

Choose $v$ with $f(v)=1$. Modulo $B_0$ the products $m(v)Z_f$ have dimension $4-z_*$ by the first test. They lie in the kernel of the second restricted test, giving [jump_cost](../FourDual40.lean#L70),

$$
\operatorname{rank}\Phi_f\le 27-(4-z_*).
$$

We use two generic conditions on $f$. Put $p_i=U_i\eta$, so $m(u)_i=u\cdot p_i$ for $\alpha(A)_i=\operatorname{tr}(U_iA)$. Require $f$ to avoid every $\operatorname{span}(p_i,p_j)$, and require the $W_i f$ to be nonzero with any pair dependent only if $W_i x,W_j x$ are dependent for every $x$. These conditions hold on a nonempty open subset of $S$ by [pair_open](../PairFree39.lean#L25) and [output_open](../OutputLine39.lean#L23). At such centers, if $z_*<4$ then $\dim H_f\le4$ by [jump_at_good](../JumpFour39.lean#L22). Equality requires $\operatorname{rank}\Phi_f\ge26$ by [requires_twenty_six](../FourDual40.lean#L53). These two technical estimates use the projected column spaces and their evaluations.

## Two independent defects cannot occur

Suppose $z_*\le2$. Then $\operatorname{rank}\Phi_f\le25$, so on the open subset just chosen $\dim H_f\le3$. We use the following consequences of the section arguments, whose detailed proofs are in Lean.

* Under $z_*\le2$, [fixed_two](../VariableFour40.lean#L125) gives $z_*=2$ and a plane in $K^I/B_0$ with basis $q_1,q_2$ such that every map $u\mapsto f(u)q_j$, for arbitrary $f\in V^*$, lies in $\operatorname{im}\Delta$. Choose linear lifts $s_j(f)\in K^I$ of these maps, as in [twins](../TwoSections40.lean#L26).
* Given these lifts and the bound $\dim H_f\le3$ throughout a nonempty open set of admissible centers, [two_maps](../RankOneError40.lean#L22) gives $\dim H=2$. For each $j$, [three_corrected](../TwoCorrection40.lean#L94) gives a subspace of columns $b$ of dimension at least three on which there exists a vector $a_j=a_j(b)$ such that for **every** $f\in V^*$,

$$
u\longmapsto B_{s_j(f)}(u)b-f(u)a_j\quad\text{belongs to }H.
$$

The two subspaces meet in dimension at least two. Fix a common $b\notin K\eta$. Choose representatives $w_j$ of $q_j$ with $\lambda(w_j)b=a_j$. Indeed, adding $\beta(C)$ with $C\eta=0$ can change this column arbitrarily since $b,\eta$ are independent.

The words $y=y_0+s_1(f_1)+s_2(f_2)$ with $y_0\in Z_*$ form a space of dimension $2+4+4=10$. Applying $\Delta$ recovers both forms. The map sending $y$ to $u\mapsto B_y(u)b-\sum_j f_j(u)a_j$ has image in $H$, hence kernel of dimension at least eight. In that kernel,

$$
m(u)y-\sum_j f_j(u)w_j\in B_{\eta,b},
\qquad B_{\eta,b}=\{\beta(C): C\eta=Cb=0\}.
$$

Indeed the left side belongs to $B_0$ and its matrix kills $b$. Thus for $L=B_{\eta,b}+Kw_1+Kw_2$ we have $\dim L\le8+2=10$ and $\dim(L:M_*)\ge8$. Each nonzero multiplier in $M_*$ kills at most two dimensions of $L$, since it kills nothing nonzero in $B_{\eta,b}$. The component bound [small_conductor](../ComponentBound.lean#L39) says that for a four-dimensional multiplier space containing $1$ with this loss bound, $\dim L\le\dim(L:M_*)+2$ implies $\dim(L:M_*)\le6$. This contradiction proves [full_three](../TwoCorrection40.lean#L146).

## One extra projected word

Suppose now $z_*=3$ and shrink $S$ to the open subset above. This is the setting of [JumpSet](../JumpDual40.lean#L18). Every further nonempty open subset contains an $f$ with $\dim H_f=4$. Otherwise [FieldData.no_three](../NoJumpThree40.lean#L71) excludes $z_*=3$ under the uniform bound $\dim H_f\le3$. At each such $f$ we have $\operatorname{rank}\Phi_f=26$. The technical exclusion [no_27](../JumpDual40.lean#L43) rules out $\dim\mathcal W=27$ for these data. Consequently

$$
\dim\mathcal W=26,\qquad \ker\Phi_f=\ker\Phi
\quad\text{whenever }\dim H_f=4.
$$

By [JumpSet.three](../JumpDual40.lean#L92), $t_*\ge3$. In fact $t_*\ge4$ would give a center with $\dim H|_{U_f}\ge4$ by [four_attained](../FourAttained40.lean#L60). This rank persists on an open subset by [keep_rank](../FourPatch40.lean#L19). If $t_*=3$, restriction preserves dimension three on an open subset by [generic_three](../ColumnsThree40.lean#L392). In either case we can work with centers satisfying

$$
\ker\Phi_f=\ker\Phi,\qquad 3\le\dim H|_{U_f}\le\dim H_f=4.
$$

Call such centers exact. In the first case choose them where the restriction has dimension four.

### A common three-space of columns

Since $\dim\ker\Phi=13$, write $\ker\Phi=B_0\oplus Kq$ and choose a functional $\sigma$ on $K^I$ vanishing on $B_0$ with $\sigma(q)=1$. Define

$$
P=\{\theta\in V:\ \exists a_\theta\in V,\quad
\Gamma(m_\theta(v)q)=a_\theta v\ \text{for all }v\}.
$$

The vector $a_\theta$ is unique and depends linearly on $\theta\in P$. We have $\eta\in P$ and $a_\eta=0$. Extend $\theta\mapsto a_\theta$ linearly to a matrix $A$ on $V$. Replacing $q$ by $q'=q-\beta(A)$ preserves its class modulo $B_0$ and makes $\Gamma(m_\theta(v)q')=0$ for all $\theta\in P$. If $P=V$, then $\Gamma(\alpha(C)q')=0$ for every matrix $C$. By [no_relation](../NoDual26.lean#L17) this forces $q'=0$, since any such nonzero relation eliminates a term from a length-$39$ formula. Hence $\dim P\le3$.

At an exact center choose $y\in Z_f\setminus Z_*$. The columns $\theta$ for which $u\mapsto B_y(u)\theta$ agrees on $U_f$ with some $F\in H$ form a subspace of dimension at least $\dim H|_{U_f}$. Indeed, the map from $V$ to $H_f/(H|_{U_f})$ has rank at most $4-\dim H|_{U_f}$. For each such $\theta$,

$$
\Gamma(m(u)m_\theta(v)y)=(Fu)v\qquad(u,v\in V).
$$

For $u\in U_f$ this follows by multiplication. Both sides as functions of $u$ belong to $\mathcal W$, since for a generator $Fu=B_z(u)b$ of $H$ the right side is $\Phi(m_b(v)z)(u)$. Equality therefore extends by exactness.

Also $m(u)y\in\ker\Phi$ for every $u$, by the restricted test and exactness. Choose $u$ with $m(u)y=\beta(B)+cq$, $B\eta=0$, $c\ne0$, possible since $y\notin Z_*$. The last display gives $c\Gamma(m_\theta(v)q)=(Fu-B\theta)v$. Thus all the agreeing columns lie in $P$. The dimension inequalities force

$$
\dim H|_{U_f}=\dim P=3
$$

and the agreeing columns fill $P$. This excludes $t_*\ge4$, proving $t_*=3$ under the present assumption. Exact centers now meet every nonempty open subset by repeating the restriction argument there. In particular they span $V^*$. These are the conclusions of [size](../Axes40.lean#L52) and [dense](../ExactOpen40.lean#L54).

### Seven dimensions of words and a mixed product

Let $Y$ be the sum of the $Z_f$ over exact centers. We have $M_*Y\subseteq\ker\Phi$. The map

$$
Y\longrightarrow V^*,\qquad y\longmapsto \big(u\mapsto\sigma(m(u)y)\big)
$$

has kernel $Z_*$. On each $Z_f$ its image is $Kf$, since it vanishes on $U_f$ and is nonzero on the extra word. Thus $\dim Y=3+4=7$ by [the scalar measurement](../SevenPool40.lean#L75).

For $\theta\in P\setminus K\eta$, put $X=M_*+m_\theta(V)$, of dimension eight by injectivity of $\alpha$. On $Y$ the map $y\mapsto ((u,v)\mapsto\Gamma(m(u)m_\theta(v)y))$ takes values among $(u,v)\mapsto(Fu)v$ with $F\in H$. We proved this on each extra word and it holds directly on $Z_*$. Its kernel $W$ therefore has dimension at least $7-3=4$. We claim

$$
XW\subseteq L=B_{\eta,\theta}+Kq',\qquad
\dim L\le9,\qquad L\cap\ker\sigma\subseteq B_0.
$$

For $z\in\ker\Phi$, write $z=\beta(B)+\sigma(z)q'$ with $B\eta=0$. Then $\Gamma(m_\theta(v)z)=(B\theta)v$. For $y\in W$ and $z=m(u)y$ this expression vanishes. For $z=m_\theta(u)y$ the mixed equation first gives $z\in\ker\Phi$. Write the expression as $b(u)v$. Commutativity gives $b(u)v=b(v)u$, so $b(u)=0$ by taking $v$ independent of $u$ when $u\ne0$. In both cases $B\theta=0$, proving the inclusion of [mixed_product](../MixedSeven40.lean#L105). The other assertions follow from $\dim B_{\eta,\theta}=8$ and $\sigma(q')=1$.

### Two applications of the component bound

Choose $\theta$ in $P$ as follows. For each subset of $I$ supporting a word $\beta(B)\in B_0$ with $B|_P\ne0$, choose one witness $B$. Avoid its kernel and $K\eta$ in $P$. This is possible by finiteness. If $0\ne m(u)+m_\theta(v)$ kills $\beta(C)\in B_0$, then $C|_P=0$. Otherwise the witness $B$ for its support is also killed. Applying $\Gamma$ gives $(B\theta)v=0$, so $v=0$ and then $\beta(C)=0$ by absence of zero divisors. Hence every such killed word lies in the four-dimensional space $L_P=\{\beta(C):C|_P=0\}$, as in [Selects.killed](../InsideSupport40.lean#L55).

We use [shrink_once](../CollapseSeven40.lean#L46). Suppose $1\in X$, $\dim W\ge4$, $XW\subseteq L$, and $\dim L+2<4+\dim X$. If every element of $L\cap\ker\sigma$ killed by some nonzero member of $X$ belongs to a subspace $J$, then

$$
XW\cap\ker\sigma\subseteq J,\qquad \dim XW\le\dim J+1.
$$

Indeed, put $C=(L:X)\supseteq W$. Decompose $XC$ into its coordinate components, the blocks on which coordinate projection preserves this space in its finest direct sum decomposition. Since $\dim L+2<\dim C+\dim X$, [component_pair](../ComponentPair40.lean#L33) gives a nonzero multiplier in $X$ vanishing on any prescribed two blocks. For $w=\sum_i w_i\in XC\cap\ker\sigma$, if $\sigma(w_j)\ne0$, replace each summand by $w_i-\sigma(w_i)w_j/\sigma(w_j)$. The sum is unchanged and each new summand lies in $\ker\sigma$ on at most two blocks. If all $\sigma(w_i)=0$, use the original summands. This proves the inclusion and the dimension bound by [component_descent](../ComponentDescent40.lean#L19).

First take $X,L$ as above, so $9+2<4+8$. We obtain $XW\cap\ker\sigma\subseteq L_P$ and $\dim XW\le5$. Next use $M_*$ as multiplier space and $XW$ as target, so $5+2<4+4$. Since $L_P\subseteq B_0$, the killed words now lie in $J=0$. Thus $\dim M_*W\le1$, contradicting $W\subseteq M_*W$. This proves [full_four](../FullFour40.lean#L54). The original inclusions $Z_*\subseteq Z_f$ are equalities by dimension.

## The response and its dual space

From here on $z_*=4$. For each $r\ne0$, the map $y\mapsto B_y(r)$ on $Z_*$ is injective since $Z_*\subseteq B_0$ and $m(r)\ne0$. Its image consists of matrices killing $\eta$ with columns in $Hr=\{T_hr:h\in H\}$. Thus

$$
4\le3\dim Hr,\qquad \dim Hr\ge2.
$$

This is [full_evaluation](../ThreeFull40.lean#L37). Define the response $R_r(x)$ by $R_r(x)(y)=x B_y(r)$ for $y\in Z_*$ and let $\mathcal R$ span all responses. Then $\ker R_r=(Hr)^\perp$. Moreover $\mathcal R^*\cong H$ by the pairing $R_r(x)\mapsto x\cdot T_hr$. It is well defined because the generators of $H$ pair by evaluating at $y$ and contracting with a column. These functionals separate responses, and the pairing detects every operator. This proves [three_equal](../ThreeFull40.lean#L33).

Evaluation at $y$ gives a table $\mathcal R\to\eta^\perp$. The tables form a four-dimensional subspace by injectivity above. If $t_*\le2$, the ambient table space has dimension at most six. For any fixed nonzero $\varphi\in\mathcal R^*$, the three-dimensional space $h\varphi$ with $h\in\eta^\perp$ must intersect the tables nontrivially. This is the needed case of [rank_one_table](../SimpleRows40.lean#L22). The technical [pure table exclusion](../FiveThree40.lean#L348) says that under the data and rectangular bound with $z_*\ge4$, no full table is $h\varphi$ with both factors nonzero. Its proof first obtains an invertible map $u\mapsto B_y(u)b$ by choosing $hb=1$, since every row of $B_y(u)$ lies in $Kh$ and $B_y(u)\ne0$ for $u\ne0$. Thus [three_full](../ThreeFull40.lean#L19) gives $t_*\ge3$.

There is also a direct check. If $\dim H=2$, every nonzero member would be invertible by $\dim Hr\ge2$. For a basis $F,G$, an eigenvalue $c$ of $F^{-1}G$ would make $G-cF$ singular.

## Why five maps are too many

Read $\Phi(y)(u)$ by left multiplication by $x$, identifying $\mathcal W$ with a space of bilinear maps $(u,x)\mapsto x\Phi(y)(u)$. It contains the sum $\mathcal C$ of two spaces

$$
\mathcal Q=\{(u,x)\mapsto L(R_u(x)):L\in\operatorname{Hom}(\mathcal R,V)\},
\qquad
\mathcal L=\{(u,x)\mapsto (s\cdot x)u:s\in V\}.
$$

Indeed $\mathcal Q$ comes from the products $y\alpha(A)$ for $y\in Z_*$ by expanding $L$ into evaluations followed by matrices, and $\mathcal L$ from $\beta(B)$ with $B\eta=s$. Their dimensions are $4t_*$ and $4$ by [probes_inj](../DualEmbedding.lean#L94) and the formulas.

Thus $4t_*\le27$. At $t_*=6$, choose $r$ with $m(r)=1$. If $R_r(b)=0$ for $b\ne0$, evaluation at $(r,b)$ kills the $24$ dimensions of $\mathcal Q$ but maps $\mathcal W$ onto $V$. Indeed one can evaluate $\Phi(m(v)\beta(B))$ there with $b\cdot B\eta=1$ to obtain $v$. This is impossible, so $R_r$ is injective. Now any nonzero intersection of $\mathcal Q$ and $\mathcal L$ gives a surjective $L$ killing $R_r(s^\perp)$, of dimension three, whereas $\dim\ker L=2$. Hence $\dim\mathcal C=28$, a contradiction proving [full_five](../FullFive39.lean#L101).

For $r\ne0$ write $\tau(r)$ for the dimension of the space of matrices $C$ with $\gamma(C)$ supported on the zeros of $m(r)$. We use two support estimates for $f\in S$.

* For $0\ne r\in U_f$, $\tau(r)\le1$ by [row_supported_one](../SupportedOne40.lean#L73).
* If $f$ avoids the pair spans of the $p_i$, then for every $i$ there is $0\ne r\in U_f$ with $m(r)_i=0$ and $\tau(r)=0$ by [clean_cut](../ZeroClasses40.lean#L53).

For independent $x_1,\ldots,x_k$, evaluating $\mathcal W$ at $(r,x_j)$ jointly has rank at least $4k-\tau(r)$. Indeed a relation with coefficient columns $v_j$ gives a matrix $\sum_j v_jx_j$ whose $\gamma$ word vanishes off the zeros of $m(r)$, by trace pairing. This matrix determines the relation. If all $x_j\in\ker R_r$, the same evaluation on $\mathcal C$ has rank at most $k$, since only the diagonal terms contribute.

Suppose $t_*=5$. Then $\dim\mathcal C\ge23$ by [twenty_three](../FiveMaps40.lean#L26). For $0\ne r\in U_f$ a pair of independent vectors in $\ker R_r$ would give rank at least seven on $\mathcal W$ and at most two on $\mathcal C$, although their dimensions differ by at most four. Thus $\dim\ker R_r\le1$. Also $\dim\mathcal C=24$, since a surjective $L$ as above would have to kill at least two dimensions of $R_r(s^\perp)$ with only a one-dimensional kernel.

The first conductor enters through [blocked_at](../FourWideFive40.lean#L39). Under the data and rectangular bound with $z\le4$, if $\dim\ker R_r\le1$ for every nonzero $r\in U_f$ at an admissible center, there is a common $0\ne b\in\bigcap_{r\in U_f}\ker R_r$. Take a center avoiding the pair spans. For each $i$ use its row $r$ from the second support estimate. Evaluation at $(r,b)$ has rank four on $\mathcal W$ and at most one on $\mathcal C$. Both kernels therefore have dimension $23$ and coincide. The coordinate generator $\Phi(e_i)$ vanishes at this evaluation, hence belongs to $\mathcal C$. This holds for every $i$, contradicting the different evaluation ranks. This gives the exclusion in [no_five](../FourWideFive40.lean#L96).

## Four maps would force a pencil with a common image line

Assume $t_*=4$, the hypotheses of [Box](../FourWide26.lean#L20). Now $\dim\mathcal C=20$, since an intersection would require an isomorphism $L$ killing $R_r(s^\perp)\ne0$ for $r\ne0$. We use the following technical results under these hypotheses.

1. [Box.dual](../FourWide26.lean#L42) gives $\dim\mathcal W=26$.
2. [Box.singular](../WideSingular40.lean#L979) gives $\ker R_r\ne0$ for every $r$. Yet $\bigcap_{r\in V}\ker R_r=0$ by [no_fixed_row](../NoFixedRowWide40.lean#L333).
3. Let $g\in S$ avoid the pair spans and suppose $\bigcap_{v\in U_g}\ker R_v=0$. For $r\in U_g$ with $\dim\ker R_r=1$, [Panel.surplus](../PlaneSurplus40.lean#L409) and [adm_iff](../PlaneSurplus40.lean#L200) give

$$
\dim\{x\in V:R_v(x)\in\operatorname{im}R_r\ \text{for every }v\in U_g\}\ge3.
$$

The last estimate uses the chart supplied by the window. In chart coordinates it counts pairs $(x,A)$ with $A:U_g\to V$ and $R_v(x)=R_r(Av)$. Projection onto $x$ has kernel of dimension $3\dim\ker R_r$. A bound of two for the displayed space would therefore give a bound of five for the pairs, persisting on an open set by minors. We can keep $\operatorname{rank}R_w=3$ on this open set as well. Since the family is singular, this rank is maximal. The linear coefficient in the four-row minors of $R_w+tR_v$ then gives $R_v(\ker R_w)\subseteq\operatorname{im}R_w$, the [additional kernel condition](../PlaneSurplus40.lean#L432). The symmetrizers from the first conductor exclude this possibility in [force_fixed](../PlaneSurplus40.lean#L369).

There is a row $r$ with $\operatorname{rank}R_r=3$. Otherwise every nonzero row has rank two. Choose a center avoiding the pair spans and for each $i$ choose its row with $\tau(r)=0$. Evaluation on a basis of $\ker R_r$ has rank eight on $\mathcal W$ and at most two on $\mathcal C$. Both kernels have dimension $18$. Again every $\Phi(e_i)$ belongs to $\mathcal C$, impossible. This is [wide_at_some](../FourWide26.lean#L71).

We may choose such an $r$ outside any two given proper subspaces, by openness of the rank condition. We can also require $r\in U_f$ for an admissible $f$ avoiding the pair spans. Indeed, start with such a center $f$ and a rank-three row $v$ outside both subspaces. Take $h$ independent of $f$ with $h(v)=0$ and choose $w$ with $f(w)=0$, $h(w)=f(v)$. Then $(f+th)(w-tv)=0$. For all but finitely many $t$ the center stays admissible and avoids the pair spans, while $w-tv$ avoids both subspaces and has rank three by the leading coefficient of a minor. See [pick_peak](../NoFourWide40.lean#L250).

At this $r$, evaluation $H\to V$ has a one-dimensional kernel. Choose $0\ne F$ in it and let $Kb=\ker R_r$. The allowed centers $g$ in $r^\perp$ form a nonempty open set in a three-space. We can ensure that $v\mapsto R_v(b)$ stays nonzero on $U_g$, since a fixed nonzero map can vanish on at most one hyperplane. We can simultaneously ensure that $F|_{U_g}$ has rank at least $\min(2,\operatorname{rank}F)$. When $\dim\ker F\ge2$, avoid $(\ker F)^\perp$, a subspace of dimension at most two. Then $U_g+\ker F=V$. Otherwise restriction already has rank at least two.

Consequently the common kernel on $U_g$ is zero, as it lies in $Kb$. For every $x$ in the space of estimate 3 and every $v\in U_g$ choose $y$ with $R_v(x)=R_r(y)$. Pairing with $F$ gives $x\cdot Fv=y\cdot Fr=0$. Thus $\operatorname{rank}(F|_{U_g})\le1$, proving $\operatorname{rank}F=1$ by [global_low](../NoFourWide40.lean#L140).

Apply this construction three times. Obtain $F$, then $G$ killing a vector outside $\ker F$, then $J$ killing a vector $r$ outside both $\ker F$ and $\ker G$. All three have rank one, so they kill a common $u\ne0$. The kernel of evaluation at $u$ in $H$ has dimension at most two. Its evaluation at $r$ kills $J\ne0$, hence spans at most a line. Since $Fr,Gr\ne0$, $F,G$ have the same image line $Ks$ and are independent. Thus $H$ contains all maps $u\mapsto p(u)s$ for $p$ in a plane of $V^*$, as in [common_range](../NoFourWide40.lean#L350).

## Excluding the pencil

Here is the argument of [no_quotient_pencil](../QuotientPencil40.lean#L647). Modulo $Ks$, the operators of $H$ span at most two dimensions. They have trivial common kernel since $\dim Hr\ge2$ for $r\ne0$, and their images span $V/Ks$ by the absence of a common response kernel. Some $F$ is therefore surjective modulo $Ks$. Indeed, a single map to a three-space cannot be injective. If both generators of a pencil have rank at most two, their kernels must be complementary planes, so the sum has image equal to the sum of their images.

Put $N_s=\{\gamma(C):Cs=0\}$. We have $(N_s:M_*)=0$. For a word $w$ in this conductor define $C_w(u)$ by $\gamma(C_w(u))=m(u)w$. The rotated multiplication identity gives

$$
C_w(u)Fv=C_w(v)Fu
$$

for all $F\in H$ by [commute](../QuotientFull40.lean#L194). Choose $F$ surjective modulo $Ks$ and $u\ne0$ with $Fu\in Ks$. Then $C_w(u)$ kills $Ks$ and the image of $F$, hence vanishes. For $w\ne0$ this contradicts [full_injection](../StarNozero40.lean#L67), which gives injectivity of $u\mapsto C_w(u)$ for every nonzero $w\in(N:M_*)$ under the prepared length-$39$ and rectangular hypotheses.

Restrict $\mathcal W$ to $x\in s^\perp$. The pencil gives eight independent maps killed by restriction, namely $(u,x)\mapsto (s\cdot x)p(u)v$ with $p$ in the plane and $v\in V$. The diagonal $(s\cdot x)u$ gives a ninth, independent by evaluation on the common kernel of the forms $p$. By trace duality this restriction has rank $\dim M_*N_s$, so [seventeen](../Seventeen40.lean#L86) gives

$$
\dim M_*N_s\le26-9=17.
$$

### Interpolation outside one class

Put $X=M_*N_s$ and choose $k=\dim X$ coordinate functionals, indexed by $J\subseteq I$, forming a basis of $X^*$. Write $w_i=\sum_{j\in J}c_{ij}w_j$ for $w\in X$. Write $\ell_i(u)=m(u)_i$ and take $e$ with $m(e)=1$. The map

$$
\operatorname{Hom}(V,N_s)\oplus K^J\longrightarrow (V^*)^J,\qquad
(A,g)\longmapsto\big(u\mapsto A(u)_j+\ell_j(u)g_j\big)_{j\in J}
$$

is injective. In the kernel $A(u)=m(u)A(e)$ on $J$, hence everywhere since both sides belong to $X$. Thus $A(e)\in(N_s:M_*)=0$, giving $A=g=0$. As $\dim N_s=12$, the annihilator of the image has dimension $4k-(48+k)\le3$ by [budget](../QuotientPencil40.lean#L73). It contains, for $u,v\in\ker\ell_i$, the tuples

$$
\left(c_{ij}\big(\ell_j(u)v-\ell_j(v)u\big)\right)_{j\in J},
$$

by interpolation of $m(u)A(v)$ and $m(v)A(u)$.

Call an entry mixed if $c_{ij}\ne0$ and $\ell_i\ne\ell_j$. For each row $i$ with a mixed entry $j$, the tuples just displayed contain a plane projecting injectively to position $j$. Fix $u\in\ker\ell_i$ with $\ell_j(u)\ne0$ and vary $v$ in $\ker\ell_i\cap\ker\ell_j$, using $\ell_i(e)=\ell_j(e)=1$. Any two such planes meet nontrivially. Thus every row with a mixed entry is mixed in the same columns, since a position that is not mixed vanishes on all its tuples.

The forms $\ell_j$ of the mixed columns span $V^*$ by [spanning](../QuotientPencil40.lean#L509). Indeed, each column $(c_{ij})_i$ belongs to $X$ as a dual basis vector. An unmixed column is supported on one class of equal $p_i$. Under the four-map hypotheses [silent_group](../QuotientPencil40.lean#L433) says that every such word of $X$ is orthogonal to all $\beta(B)$. If the mixed forms vanished on $v\ne0$, interpolation would make every $m(v)\gamma(C)$ with $Cs=0$ orthogonal to all $\beta(B)$. But its pairing is $vCB\eta$, which can be nonzero since we may choose $C$ with $Cs=0$ and $vC\ne0$, then prescribe $B\eta$ freely.

If two mixed rows $i,l$ had distinct forms, take $u\in\ker\ell_i$ with $\ell_l(u)\ne0$ and vary $v$ in $\ker\ell_i\cap\ker\ell_l$. Applying $\ell_l$ to the tuple gives entries $-c_{ij}\ell_j(v)\ell_l(u)$, which detect $v$ by spanning. This gives a plane disjoint from the plane for row $l$, impossible.

Hence only one class of equal $p_i$ can have mixed entries. Its index set $J_0$ has size at most three by [group_size](../QuotientPencil40.lean#L427). For any class $C$ and $z\in N_s$, interpolate the values $z_j$ on $J\cap C$ and zero on $J\setminus C$. Off $J_0$ the resulting word agrees with $z$ on $C$ and vanishes elsewhere. Since $X\perp B_0$ by multiplication, taking $z=\gamma(vx)$ for arbitrary $v$ gives [quiet_classes](../QuotientPencil40.lean#L600). For every $B$ with $B\eta=0$ and $\beta(B)|_{J_0}=0$, every $x\in s^\perp$ and every class $C$,

$$
x\sum_{i\in C}\beta(B)_iW_i=0.
$$

### A contradiction from the remaining terms

Choose $t$ with $t\cdot s=1$. Imposing also $tB=0$ leaves a space $\mathcal B$ of dimension at least $12-3-3=6$, since $tB\in\eta^\perp$. Pick one representative $j$ per class. In the formula for $xBA$ with $B\in\mathcal B$ and $x\in s^\perp$, the displayed identity allows replacing $U_i$ by $U_i-U_j$. Every nonzero difference has rank one by [Picks.rank](../ClassCross40.lean#L52). A class with a nonzero difference has size at most two by [split](../FourCount40.lean#L100), so at most $\lfloor39/2\rfloor=19$ indices remain.

Write the remaining differences as $a_i b_i$ with column $a_i$ and row $b_i$. The linear map

$$
\mathcal B^4\longrightarrow K^{\{\text{remaining indices}\}},\qquad
(B_j)_{j=1}^4\longmapsto
\left(\sum_j (a_i)_j\beta(B_j)_i\right)_i
$$

is injective. For a tuple in its kernel, apply the modified formula to $B_j$ and the matrix unit $E_{qj}$ and sum over $j$. Since $\operatorname{tr}(a_i b_i E_{qj})=(a_i)_j(b_i)_q$, every $x\in s^\perp$ kills $\sum_j B_jE_{qj}$ on the left. So does $t$, hence the sum vanishes. Its $j$th column is the $q$th column of $B_j$. Varying $q$ gives the claim. This forces $24\le4\dim\mathcal B\le19$, the contradiction of [class_cross](../ClassCross40.lean#L221).

Thus [no_four_wide](../NoFourWide40.lean#L453) leaves precisely $t_*=3$. Together with $z=z_*=4$, the original data and the rectangular bound, this is [Narrow](../NarrowThree40.lean#L22). The action $h\mapsto T_h$ is faithful and each nonzero argument has evaluation dimension at least two. The images together span $V$ by [Narrow.covers](../NarrowThree40.lean#L39).

---

Continue to [Chapter 6. Excluding a rank-one map](one.md).
