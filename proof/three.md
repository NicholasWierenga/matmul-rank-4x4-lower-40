# Excluding a three-dimensional second conductor

[Contents](README.md) · [Previous chapter](small.md) · [Next chapter](conclusion.md) · [PDF](rank40.pdf)

Suppose $z=3$. We work at the column $\eta$ of the [reduction](../ReductionForty.lean#L74), in the normalization with $1\in M_*$. We use the rectangular bound $33$, the [data on the open set](../Setup39.lean#L62) $S$ of normals, polar genericity and [dense good charts](../NoPlane40.lean#L24). Here and below a dense choice can be made in every nonempty line-open set. For $f\in S$ write $U_f=\ker f$, $M_f=m(U_f)$ and $Z_f=(B_0:M_f)$. Thus $\dim Z_f=3$ throughout $S$. In addition to $Z_*=(B_0:M_*)$, put

$$
D_*=(N:M_*),\qquad E_*=M_*D_*,\qquad d_*=\dim D_*.
$$

Write $\Gamma(y)=\sum_i y_i W_i$ for reconstruction from the output matrices. In our trace convention [the multiplication identity](../DualSpan.lean#L39) gives

$$
\Gamma(\alpha(A)\beta(B))=BA,\qquad
\Gamma(m(u)\beta(B))=(B\eta)u^{\mathsf T}.
$$

In particular $B_0$ lies in the space

$$
Q=\{y:\Gamma(m(u)y)=0\text{ for every }u\in V\}.
$$

The space $Q$ is the kernel of the [dual map](../DualSpan.lean#L21) $y\mapsto((u,t)\mapsto t^{\mathsf T}\Gamma(m(u)y))$. Pairing the defining identity with any matrix by trace gives $Q\subseteq(M_*N)^\perp$. We use $\dim B_0=12$, injectivity of the three coefficient maps and the absence of zero products between nonzero elements of $M_*$ and $B_0$. For instance, a word in $B_0$ supported on a set where some nonzero $m(u)$ vanishes must be zero.

## Vanishing full conductor

Suppose first that $z_*=0$. We will find a three-dimensional space of defects which can be lifted in **every** direction. A singular quadric through the coordinate points of $M_*$ will then force all lifts in one direction to live on at most two coordinates.

### The fixed space of defects

Let $\pi:K^I\to K^I/B_0$ be the quotient map and set $\Delta(x)(u)=\pi(m(u)x)$. The kernel of $\Delta$ is $Z_*$, so $\Delta$ is injective. For $f\in S$ there is a three-dimensional space $W_f$ with

$$
\Delta(Z_f)=f\otimes W_f,\qquad (f\otimes y)(u)=f(u)y.
$$

Fix $v$ and shrink $S$ to a nonempty open set on which $f(v)\ne0$, so $W_f=\Delta(Z_f)(v)$. Write $W=\sum_f W_f$, $k=\dim W$, $L=\pi^{-1}W$ and $Y_L=(L:M_*)$. Then

$$
\sum_f Z_f\subseteq Y_L\subseteq M_*Y_L\subseteq L,\qquad \dim L=12+k.
$$

We give the dimension argument for $k=3$ from [Drift.fixed](../NullPlane40.lean#L521). For a subspace $P$ of normals let $G(P)$ and $W(P)$ be the sums of $Z_f$ and $W_f$ over $S\cap P$. If $P\subseteq R$ and $S\cap R$ contains a normal outside $P$, then

$$
\dim G(R)\ \ge\ \dim G(P)+\dim W(R).
$$

Indeed, choose $u$ annihilated by $P$ but not by that normal. Evaluation of $\Delta$ at $u$ kills $G(P)$ and its image on $G(R)$ contains every $W_g$ with $g(u)\ne0$. These span $W(R)$ by specialization along lines. The condition that a given fibre is contained in a fixed subspace is closed where the fibre dimension is constant, by the minors of the defining map restricted to that subspace. See [specialize_many](../NullPlane40.lean#L41) and [grow_to](../NullPlane40.lean#L134).

Assume $k\ge4$. Start with a line meeting $S$, then adjoin a normal contributing a new value. At the third step do this again if possible, and otherwise adjoin any normal of $S$ outside the plane. Finally pass to the whole space. The four contributions give

$$
\dim Y_L\ge 3+4+\min(k,5)+k.
$$

We also use the [flag bound](../NullPlane40.lean#L347) $k\le6$. Here is the interpolation behind it. If $k\ge5$, a two-dimensional space of normals can contribute at most four value dimensions. Otherwise the same count would give at least $3+5+5+k>12+k$. Thus for two distinct value spaces their sum has dimension four and contains all values along their projective line. When $W_f\not\subseteq W(P)$ and $P$ meets $S$, this implies

$$
W(P+Kf)=W(P)+W_f.
$$

For a normal $p+cf$ in $S$ with $p\in P$, perturb $p$ by $tg$ for $g\in S\cap P$. For general $t$, $p+tg$ is proportional to $g+t^{-1}p\in S$, so the line argument applies. Specialize back at $t=0$ as above. Moreover $W_f$ intersects $W_g$ in dimension at least two. Each such extension therefore adds just one value dimension, and starting from three we can extend at most three times. This proves the bound [by induction](../NullPlane40.lean#L294).

Consequently $\dim L\le18$ and $\dim L-\dim Y_L\le1$. We claim $M_*Y_L\ne L$. Otherwise [the component lemma](../Exception39.lean#L23) gives, for a chosen $f\in S$, a nonzero $u\in U_f$ such that on every coordinate component of $L$ either $m(u)$ vanishes or all words of $M_*$ are constant. Coordinate components are the minimal nonempty blocks whose coordinate projections preserve the space. Each constant block has at most three indices by [split](../FourCount40.lean#L100) and [proportional_three](../Multiplicity39.lean#L100). By the [triple condition](../TripleOpen.lean#L17), on each such block $\beta(B)$ agrees with some word of $B_0$. Project these words onto the corresponding blocks and sum. Since the projections preserve $L$, the map

$$
L\longrightarrow K^{4\times4},\qquad y\longmapsto\Gamma(m(u)y)
$$

attains every $(B\eta)u^{\mathsf T}$ and has rank at least four. But its kernel contains $B_0+m(v)Z_f$, of dimension $12+3$, since $m(u)Z_f\subseteq B_0\subseteq Q$ and the factors commute. Its rank is at most $18-15=3$.

The strict inclusion $M_*Y_L\subsetneq L$ forces $k=4$ by the four contributions above. Now $\dim L=16$. The [proper inclusion estimate](../FourCount40.lean#L207) excludes any $L\supseteq B_0$ of dimension at most $17$ with $\dim L\le\dim(L:M_*)+1$ and $M_*(L:M_*)\subsetneq L$ under our preparation, triple and rectangular hypotheses.

Thus $k=3$ and every $W_f=W$. Since $S$ spans $V^*$, every $f\otimes y$ with $y\in W$ lifts under $\Delta$, even for $f$ outside $S$. In particular $\dim Y_L\ge12$. Also $L\subseteq Q$. Indeed for any $u$ choose a nonzero $f$ annihilating $u$ and $w$ with $f(w)=1$. For $y\in W$ lift $f\otimes y$ to $x$. Then $m(w)x$ represents $y$ and $\Gamma(m(u)m(w)x)=0$ since $m(u)x\in B_0$. This proves the assertions of [fixed_plane](../NullPlane40.lean#L641).

### Bounding the square of the row space

We have $L=Q$ since $\dim L=15$ and [quiet_cap](../NullPlane40.lean#L661) gives $\dim Q\le15$ under our chart and genericity hypotheses. This last estimate combines [no_five](../NoFive40.lean#L30), which gives $\dim(N:M_f)\le4$ on a refined chart, with [small_dual](../DualFirst40.lean#L17) and [invariance of the dual map](../QuietBudget.lean#L72).

Put $Y=(Q:M_*)$. The following [growth estimate](../QuadraticUpper40.lean#L21) applies inside our fifteen-dimensional $Q$. If $F\subseteq Q$ and $A=(F:M_*)$ has dimension at least eleven, then $\dim M_*A\ge\dim A+3$. To see the count, put $B=M_*A$ and attach to each coordinate component $G$ of $B$ the weight $\dim(M_*|_G)-1$. The sum of the weights is at most $\dim B-\dim A$ by the conductor component inequality [used here](../QuadraticUpper40.lean#L59). If the gain is $j\le2$, each restriction has rank at most three. The section of $B$ supported on $G$ then meets $B_0$ trivially, hence has dimension at most three. The sections on blocks of weight zero together have dimension at most $2\dim Q-24=6$ by [crossed_sum](../QuietCross40.lean#L19). Indeed, on each such block with nonzero section, [ordinary](../Ordinary39.lean#L22) puts the column spaces of the first coefficient matrices in a common line, so their ranks are at most one and [line_two](../SharpLines40.lean#L14) bounds the block size by two. Adding all sections gives $\dim A+j\le6+3j$, impossible.

Applying this estimate first to $Q$ and then, if necessary, to $Y$ gives

$$
\dim Y=12,\qquad M_*Y=Q,\qquad \dim(Y:M_*)\le10.
$$

There is an $a\in M_*$ with $\dim(Y+aY)\ge14$. Otherwise all maps $y\mapsto ay\bmod Y$ on $Y$ have rank at most one. A linear family of such maps has either a common image line or a common kernel hyperplane, since two rank-one maps with independent images and independent defining forms have sum of rank two. The first alternative contradicts $\dim Q/Y=3$, the second the last inequality. Choose $b\in M_*$ with $Q=Y+aY+bY$. Then

$$
X=M_*Q\subseteq Q+aQ+bQ,\qquad \dim X\le15+3+1=19.
$$

Indeed $aY\subseteq Q$ and $b(Y+aY)\subseteq Q+aQ$. See [nineteen](../QuadraticUpper40.lean#L321).

The space $Q$ has one coordinate component. Its weights sum to at most three and are all positive by [no_point_block](../NoPoint40.lean#L67), since $B_0\subseteq Q$ and the triple condition holds. With two or more components each weight would be at most two, each section of dimension at most three as above, giving $\dim Q\le9$. A coordinate projection preserving $X$ preserves $Q$ as well, because it commutes with multiplication by each $m(u)$ and $X\subseteq\ker\Gamma$. Thus $X$ too has one component. Put $A=M_*^2$. Since $X=AY$ we have $Y\subseteq(X:A)$ and $A(X:A)=X$. Applying the same component inequality with multiplier $A$ containing $1$ yields

$$
\dim M_*^2-1\le\dim X-\dim(X:A)\le19-12=7.
$$

This is [square_bound](../QuadraticUpper40.lean#L387).

### Differentiating a singular quadric

Write $m_\theta(u)=\alpha(\theta u^{\mathsf T})$ and $m_\theta(u)_i=u^{\mathsf T}p_i(\theta)$ in our normalization. Put $p_i=p_i(\eta)$. The map $C\mapsto(p_i^{\mathsf T}Cp_i)_i$ on symmetric matrices has rank at most eight, hence kernel dimension at least two. The determinant on a pencil in this kernel has a projective zero over $K$. Choose a [nonzero singular member](../QuadraticLower40.lean#L47) $C$ and $0\ne f\in\ker C$, identified with a covector.

By the freedom of $\eta$ over the **original** coefficient entries, for each $\theta$ choose a derivation $\delta$ killing those entries with $\delta\eta=\theta$. Before normalization the points are $c_i p_i$ for units $c_i$, and their derivatives are $c_i p_i(\theta)$. Differentiate the vanishing quadric at those original points, then divide the result by $c_i^2$. If $C_j$ denotes row $j$ of $C$, symmetry gives

$$
\sum_j m_\theta(e_j)m(C_j)
=-\tfrac12(p_i^{\mathsf T}(\delta C)p_i)_i\in M_*^2.
$$

In particular we need no assumption on $\delta c_i$ or $\delta C$ [in the derivative argument](../QuadraticLower40.lean#L124).

For $y\in W$ take $x$ with $\Delta(x)=f\otimes y$. Then $x\in Y$ and $m(C_j)x=\beta(B_j)\in B_0$ because $Cf=0$. Multiply the display by $x$ and apply $\Gamma$. The right side vanishes since $M_*^2Y=M_*Q$. Thus

$$
\sum_j (B_j\theta)e_j^{\mathsf T}=0\qquad\text{for all }\theta.
$$

Every $B_j$ vanishes. For a nonzero row $C_j$, the nonzero word $m(C_j)$ now kills every $m(u)x\in B_0$ with $f(u)=0$. Hence all these products vanish by the no-zero-product property [as in word_zero](../QuadraticLower40.lean#L203).

Consequently $x\in Q$ is supported where $p_i\in Kf$. All such points coincide because $1\in M_*$. The section of $Q$ there has dimension at most two by [few](../QuadraticLower40.lean#L253), again using the common column line bound when the section is nonzero. Yet for any $w$ with $f(w)=1$, the map $x\mapsto\Delta(x)(w)$ on this section has image containing $W$, of dimension three. This [excludes $z_*=0$](../QuadraticLower40.lean#L328).

## Positive full conductor

Assume $1\le z_*\le3$. For a word $s$ and a row $x$ write

$$
\beta(B_s(x))=m(x)s,\qquad \gamma(C_s(x))=m(x)s
$$

whenever the respective right sides belong to $B_0$ and $N$. In particular $B_s(x)\eta=0$ whenever we use $B_s(x)$. Recall that $H$ is spanned by $x\mapsto B_s(x)y$ for $s\in Z_*$ and $y\in V$. Write $H_f$ for the analogous space on $U_f$ using $Z_f$. It contains $H|_{U_f}$.

On a chart put $M=M_f$, $D=(N:M)$, $d=\dim D$ and $p=\dim MB_0$. Denote by $\mathcal A_f$ the space of maps $U_f\to V$ of the form $x\mapsto x^{\mathsf T}C$ with $\gamma(C)\in MD$. Write $b=\dim\mathcal A_f$, and $\operatorname{ev}_x$ for evaluation on this space. For $s\in D$ the map $Y_s(x)\in\mathcal A_f$ sends $u$ to $u^{\mathsf T}C_s(x)$. We have two symmetries

$$
Y_s(x)(u)=Y_s(u)(x),\qquad
A(x)\cdot F(u)=A(u)\cdot F(x)
\quad(A\in\mathcal A_f,\ F\in H_f)
$$

by [symY](../FiberEval.lean#L54) and [column_pair](../ChartRank40.lean#L16). We use the additional chart normalization $1\in M$ when required. Scaling $\alpha$ by $c^{-1}$ and $\gamma$ by $c$ coordinatewise sends $Z_f$ to $cZ_f$ and $D$ to $c^2D$. Thus the matrix realizations, the spaces of maps and all indicated dimensions are unchanged [under scaling](../ScaleFirst40.lean#L26).

### Reduction to regular evaluation

By [to_rich](../Boundary40.lean#L51) we have $z_*+4\le3t_*$, hence $t_*\ge2$, and can choose [refined charts](../Refined40.lean#L883) densely with $\dim H_f\ge3$. The estimate uses $d\le4$ from [no_five](../NoFive40.lean#L30) in [full_count](../FullColumns40.lean#L49). On all these charts we have $\operatorname{rank}Y_s\ge2$ for every $0\ne s\in D$.

First $d_*\le1$. Otherwise [star_projection](../Refined40.lean#L914) and [column_limits](../ChartRank40.lean#L92) give $d_*+3\le b\le5$, hence $d_*=2$ and $b=5$. The [first product bound](../FirstProduct40.lean#L72) and [full_at_most_five](../FullRankBound40.lean#L129) give $\dim E_*=5$. In this equality case nonzero factors in $M_*$ and $D_*$ have [nonzero product](../Intertwine40.lean#L22). The [argument for these dimensions](../NoTwoStar40.lean#L98) uses that $H$ has a rank-two member $F$ and the matrices in $\gamma^{-1}(E_*)$ kill a common nonzero vector, by [low](../SameImage40.lean#L31), [some_two](../FullRankBound40.lean#L61) and [miss](../SameImage40.lean#L131). Choose the chart so that $U_f$ misses a chosen nonzero kernel vector of $F$, retaining rank two. By [star_equal](../MomentThree40.lean#L214), $\mathcal A_f$ comes entirely from $\gamma^{-1}(E_*)$. Thus its values lie in a fixed hyperplane. For a good chart with $z=3$, $b=5$, [no_flat_five](../NoTwoStar40.lean#L47) excludes this coexistence with a full column map of restricted rank two.

Call the case [regular](../RegularCase40.lean#L15) if densely there are good charts with $\dim H_f\ge3$, the same rank condition on $Y_s$, and

$$
p\le21,\qquad d=3,\qquad b=4,\qquad
\operatorname{ev}_x:\mathcal A_f\longrightarrow V
\text{ bijective for some }x\in U_f.
$$

Here we retain $d_*\le1$ and the bounds on $z_*,t_*$ above. Suppose the regular case fails. On a nonempty open set no such chart exists. The [projected budget](../ExtraProduct40.lean#L56) and [extra product estimate](../ExtraProduct40.lean#L39) give

$$
6\le d+3,\qquad p+d\le23+d_*\le24.
$$

If charts from our dense family with $p=21$ failed to occur densely, then $p\le20$ would hold on that family inside some nonempty open set. Intersecting with any further nonempty open set shows that these shorter charts themselves occur densely. This would imply regularity by [regular_of_short](../NoFlat40.lean#L439). More explicitly, on these charts [regular_or_flat](../NoFlat40.lean#L423) gives either regular evaluation or a line $L$ with all values of $\mathcal A_f$ orthogonal to $L$, $b\ge4$, and every nonzero map induced by $H_f$ modulo $L$ injective. For $z=3$, $z_*>0$, $t_*\ge2$, [no_flat](../NoFlat40.lean#L397) excludes a dense family of this latter kind with $p\le20$.

Thus $d_*=1$, and densely $p=21$, $d=3$, $b\le5$. These are the [boundary hypotheses](../Boundary40.lean#L85).

### The first product at the boundary

Choose $0\ne w\in D_*$ and set $C(x)=C_w(x)$. The matrices $C(x)$ fill $\gamma^{-1}(E_*)$ and $x\mapsto C(x)$ is injective by [full_form](../BoundaryRows40.lean#L280) and [full_injection](../StarNozero40.lean#L67). Let $R$ span their rows. Equivalently $\dim R$ is the dimension of the system of symmetric forms $S_y:x\mapsto C(x)y$, whose kernel in the parameter $y$ is $R^\perp$. This system has no common radical, and

$$
C(x)F(u)=C(u)F(x)\quad(F\in H)
$$

by [concise and column_full](../CubicThree40.lean#L52).

We use three technical row estimates, all under the boundary hypotheses and the rectangular bound.

* [two_rows](../BoundaryRows40.lean#L334) gives $\dim R\ge2$.
* [Boundary.not_two](../PlaneComponents40.lean#L383) excludes dimension two. Indeed [two_extension](../PlaneComponents40.lean#L237) would give a ten-dimensional $L\subset B_0^\perp$ containing the eight-dimensional $\gamma$-image of matrices with rows in $R$, with $\dim(L:M_*)\ge9$. The weights for $M_*(L:M_*)$ sum to at most one. The weight-zero sections contribute at most four dimensions by [code_class](../PlaneComponents40.lean#L306) and [row_crossed](../PlaneComponents40.lean#L335), the remaining section at most three by [code_section](../PlaneComponents40.lean#L285). This gives at most seven instead of at least nine.
* [Boundary.not_three](../NoThreeRows40.lean#L263) excludes dimension three. Its proof finds a chart on which $\operatorname{rank} C(x)\ge2$ for every nonzero $x\in U_f$, restriction of the forms to maps on $U_f$ is injective, and $x\mapsto S_{F(x)}$ is nonzero there for some $F\in H$. The system contains a nonzero square. By [low_on_chart](../NoThreeRows40.lean#L225) every linear family $x\mapsto A_x$ in this system with $A_x u=A_u x$ on $U_f$ has rank at most one. Applying this also to sums [forces a shared kernel](../CubicThree40.lean#L106). For each $T\in H_f$, the family $x\mapsto S_{T(x)}$ has the [required symmetry](../CubicThree40.lean#L75), hence $T$ takes $\ker(S_{F(\cdot)}|_{U_f})$ into $R^\perp$, a line. Since $U_f$ [contains a row with no zero coordinate in its word](../NoThreeRows40.lean#L213), the [line estimate](../LineLimit40.lean#L292) bounds that kernel by one dimension, contradicting rank-nullity on $U_f$.

Thus $R=V$. Under these [four-row hypotheses](../SimplePoint40.lean#L52), [simple_point](../SimplePoint40.lean#L517) gives $0\ne s$ with $\operatorname{rank} C(s)\le1$, while [hessian](../Hessian40.lean#L286) gives an invertible $C(r)$. For the latter, [invertible](../SimplePoint40.lean#L393) and [choose_shift](../Hessian40.lean#L91) supply $F,G\in H$ with $F$ invertible and every eigenspace of $F^{-1}G$ of dimension at most two. The kernel of $C(r)F$ is [stable under $F^{-1}G$](../Hessian40.lean#L247) by exchange and symmetry of the forms $S_y$. The [finite avoidance lemma](../Hessian40.lean#L200) gives $r$ where $C(r)F$ is injective on every such eigenspace, so the kernel is zero.

### A pair of rows and the full responses

Call $r$ live if $m(r)$ has no zero coordinate. We can choose the preceding $r$ live by openness and $1\in M_*$. For $P=\langle m(r),m(s)\rangle$ write $Z_{r,s}=(B_0:P)$. For $z'\in Z_{r,s}$ the rotated multiplication identity gives

$$
C(r)B_{z'}(s)=C(s)B_{z'}(r)
$$

since both sides use the same coordinate products [in the rotated formula](../NoPositive40.lean#L44). Hence $B_{z'}(s)$ has image in a fixed space of dimension at most one and kills $\eta$. This allows at most three dimensions. The map $z'\mapsto B_{z'}(s)$ is injective since $m(s)m(r)z'=0$ forces $m(r)z'=0$ by the no-zero-product property, and $r$ is live. We have obtained

$$
r\text{ live},\qquad s\ne0,\qquad \dim Z_{r,s}\le3. \tag{1}
$$

We record the consequence of (1) whenever normalized charts with $d\le3$ occur densely, as they do both at the boundary and in the regular case. Define

$$
\rho_x(y)(z')=y^{\mathsf T}B_{z'}(x)\quad(z'\in Z_*),\qquad
\mathcal R=\sum_x\operatorname{im}\rho_x.
$$

Then [sparse_four](../RegularAlgebra40.lean#L18) gives $z_*=3$ and $\dim\mathcal R\ge4$. Indeed [sparse_open](../RegularSparse40.lean#L164) supplies pairs satisfying (1) inside $U_f$ for a nonempty open set of $f$. Choose such a chart with $d\le3$, and denote its pair again by $r,s$. In the following calculation $P=\langle m(r),m(s)\rangle$ refers to this new pair. Two [distinct hyperplanes in our window through the pair](../SecondCenter.lean#L22) have conductors intersecting in $Z_*$, both contained in $Z_{r,s}$. Thus $6\le3+z_*$. The two rows are independent, since otherwise $\dim Z_{r,s}=12$ by liveness. Completing them to a basis of $U_f$ with a live third row, [two_direction](../PlaneBudget.lean#L160) gives

$$
2\cdot12+3\cdot16\le39+\dim(PN)+3+3.
$$

Thus $\dim(PN)\ge27$, forcing $\dim Q=12$ since $B_0\subseteq Q\subseteq(PN)^\perp$. Equivalently the dual map has rank $27$. The response space is nonzero by injectivity of $\beta$ and $1\in M_*$. The technical [no_dual_27](../NoDual27.lean#L67) excludes dual rank $27$ with $0<\dim\mathcal R\le z_*$ under our data and rectangular bound.

Now $\dim\mathcal R\le t_*$ by [duality with the column maps](../FullColumns40.lean#L15). Whenever $C(x)$ is invertible, $F\mapsto F(x)$ on $H$ is injective by exchange and therefore surjective. It follows that $\operatorname{ev}_x$ on $\mathcal A_f$ is injective if $x\in U_f$, by the second chart symmetry. For $f$ in a nonempty open set, $U_f$ contains such an $x$ [by good_charts](../NoPositive40.lean#L131). Intersecting this set with any prescribed nonempty open set, we can choose a boundary chart there. Now [rank_gap](../YGap.lean#L40) gives $3=d<b\le4$, hence regular evaluation. This contradicts failure of regularity and proves the [reduction to the regular case](../NoPositive40.lean#L240).

## From regular charts to a commuting action

We now assume only the regular case, so we must establish (1) afresh. On a regular chart choose a live row $r$ with bijective evaluation and put

$$
P_f(x)=\operatorname{ev}_x\operatorname{ev}_r^{-1}\qquad(x\in U_f).
$$

Such a row exists by [openness](../RegularAnchor40.lean#L134). The vectors $Y_s(r)(r)$ for $s\in D$ fill a hyperplane $J_0$ of $V$. Indeed, vanishing of this vector gives $Y_s(r)=0$ by bijectivity, then $Y_s(x)(r)=0$ for all $x$ by symmetry, hence $Y_s=0$ and $s=0$. On $J_0$ the operators commute since $P_f(x)P_f(y)Y_s(r)(r)=Y_s(y)(x)$. If $r,x,y$ form a basis, $P_f(x),P_f(y)$ have no common eigenvector in $J_0$, since such a vector would make $Y_s$ have rank at most one. The [commutator lemma](../Avoids.lean#L23) for a pair commuting on a hyperplane containing no common eigenvector gives commutativity on all of $V$ [as applied here](../RegularOp40.lean#L112).

We use the [extension lemma](../RegularAnchor40.lean#L161) in its regular-case form. It supplies a fixed live $r$ and a nonempty relatively open family of normals in $S$ annihilating $r$, with commuting linear families $P_f$ on $U_f$, $P_f(r)=1$, and

$$
(P_f(x)y)^{\mathsf T}B_{z'}(r)=y^{\mathsf T}B_{z'}(x)
\qquad (x\in U_f,\ z'\in Z_{r,x},\ y\in V).
$$

The construction retains a pair with the hyperplane property just proved. It also controls the space of vectors $y$ with $y^{\mathsf T}B_{z'}(r)=0$ for all $z'\in Z_f$, bounding its dimension by one. The lemma uses rational continuation of the operators from a chart with invertible evaluation [via a choice of basis](../RegularPassage40.lean#L116).

Here is how [RegularCase.no_rich](../RegularCharacter40.lean#L322) gives (1). Suppose every live $r$ and nonzero $s$ gave $\dim Z_{r,s}\ge4$.

* If the operators agree on overlaps, they [extend linearly](../RegularGlue40.lean#L50) to a commuting family $P(x)$ on $V$. By [often_pair](../RegularRank40.lean#L43), nonzero $x$ lying on one of these hyperplanes meet every nonempty open set. On them the glued operator satisfies the pair identity. With this density and the pair assumption, [rank_everywhere](../RegularRank40.lean#L142) gives rank at least two for $x\ne0$. Let $J_0=\ker\lambda$ be the distinguished hyperplane for a pair $A,B$ as above. Any operator commuting with $A,B$ and having image in $J_0$ is zero, since a nonzero invariant image would contain a common eigenvector. Thus $x\mapsto\lambda P(x)$ is an isomorphism onto $V^*$. Take a common eigenform $\lambda P(x)$ of $A,B$ with eigenvalues $a,b$. Then $(A-aI)P(x)$ and $(B-bI)P(x)$ have images in $J_0$, so both vanish. Hence $\operatorname{im}P(x)$ consists of common eigenvectors and zero, giving rank at most one [by the centralizer argument](../Centralizer.lean#L55).
* If agreement fails, the [joint quotient lemma](../RegularQuotient40.lean#L30) under the same pair assumption gives, after shrinking, a linear family $T(x):V\to K^3$ of rank at least two for $x\ne0$, with $T(r)$ onto and $T(r)P_f(x)=T(x)$ on each $U_f$. The [dimension](../RegularQuotient40.lean#L219) and [character](../RegularCharacter40.lean#L20) lemmas for this quotient give a plane $J_1\subset K^3$ and $\chi\in V^*$ with $\chi(r)=1$ and $\operatorname{im}T(x)=J_1$ for every nonzero $x\in\ker\chi$. By [independent_pair](../RegularCharacter40.lean#L156) and [choose_rows](../RegularCharacter40.lean#L221), some $x,y\in U_f\cap\ker\chi$ on a common chart satisfy $\ker T(x)\cap\ker T(y)=0$. Yet $P_f(x),P_f(y)$ commute and both have image in the proper subspace $T(r)^{-1}J_1$. They have a [common nonzero kernel vector](../RegularCharacter40.lean#L79), a contradiction.

This proves (1), hence $z_*=3$ and $\dim\mathcal R\ge4$. The displayed identity for $P_f$ gives $\rho_r P_f(x)=\rho_x$ on each $U_f$. Two distinct such hyperplanes span $V$, so $\mathcal R=\operatorname{im}\rho_r$ and $\rho_r$ is injective. Thus $P(x)=\rho_r^{-1}\rho_x$ is well defined, linear in $x$, and agrees with each $P_f(x)$ on its hyperplane. It has $P(r)=1$. Commutativity extends by bilinearity. For each $x\in U_f$ there is another hyperplane in the family containing $x$, so $P(x)$ commutes with $P(y)$ for every $y$ in the sum of the two hyperplanes. See [bilinear_fill](../RegularGlue40.lean#L35) and [full_action](../RegularAlgebra40.lean#L83).

## Two independent defects of the first conductor

For any nonzero $f$ put $O_f=(M_f B_0)^\perp$ and put $O=(M_*B_0)^\perp$. On regular charts the extra product estimate gives $\dim O_f\ge19-d_*$. This holds for every nonzero $f$ by [specialization](../RegularSaturation40.lean#L63). For a pair $u,s$ as in (1), the map on $B_0\oplus B_0$ given by $(a,b)\mapsto m(s)a-m(u)b$ has kernel isomorphic to $Z_{u,s}$ via $z'\mapsto(m(u)z',m(s)z')$, since $u$ is live. Thus $\dim(LB_0)\ge21$ for $L=\langle m(u),m(s)\rangle$ [by pair_bound](../RegularSparse40.lean#L17). For each $x$ choose a nonzero $f$ annihilating $u,s,x$. Then

$$
18\le19-d_*\le\dim O_f\le\dim(LB_0)^\perp\le18.
$$

It follows that $d_*=1$ and $O_f=(LB_0)^\perp$ for each such choice. Varying $x$ gives $O=(LB_0)^\perp$, of dimension eighteen [as in saturated](../RegularSaturation40.lean#L74). Since $N\subseteq O$ by multiplication and $\dim N=16$, the quotient $O/N$ has dimension two.

Return to the anchor $r$ of the commuting action and choose $0\ne w\in D_*$. There is an isomorphism $\tau:V\to V$ satisfying

$$
t^{\mathsf T}C_w(x)=P(t)\tau(x)=P(x)\tau(t).
$$

Indeed take $\tau(x)=x^{\mathsf T}C_w(r)$. Exchange of $C_w(x)B_{z'}(r)$ with $C_w(r)B_{z'}(x)$ and injectivity of $\rho_r$ give the last expression, then symmetry gives the first. Injectivity follows from that of $x\mapsto C_w(x)$. Consequently

$$
x\circ y=\tau^{-1}(P(x)\tau(y)),\qquad P(x\circ y)=P(x)P(y).
$$

The second identity follows by evaluating on $\tau(t)$ and using commutativity and exchange. These are the [cyclic action](../RegularCyclic40.lean#L24) and its [multiplication law](../RegularCyclic40.lean#L64).

We now use the [normalized lifting lemma](../RegularNormalLift40.lean#L73). Under regularity, for every class in $O/N$ there are a representative $q$ and a vector $b\in V$ such that for every $f\in V^*$ there are $y\in K^I$ and $d'\in V$ with matrices $C_x$ satisfying

$$
m(x)y=\gamma(C_x)+f(x)q,\qquad
t^{\mathsf T}C_x=P(x)\big(P(t)d'+f(t)b\big)
\quad(x,t\in V). \tag{2}
$$

For the first equation, on the open set of normals whose hyperplanes contain a pair as in (1) we have $O_f=O$. Fix $x$ with $f(x)=1$. The map $y\mapsto m(x)y\bmod N$ on $(N:M_f)$ has kernel $D_*$ and image in $O/N$. The inclusion follows by commuting $m(x)$ past $m(u)$ for $u\in U_f$ and using $M_*N\subseteq B_0^\perp$. The image has dimension at least $3-1=2$ by [the lower bound on all fibres](../RegularFirst40.lean#L89). This gives all classes, then [all normals by linearity](../RegularLift40.lean#L78). For the second equation the proof [adjusts the representative modulo $N$](../RegularLift40.lean#L190) to transport rows by $P(x)$ and [normalizes at $r$](../RegularNormalLift40.lean#L56).

Apply (2) to two independent classes. Linear combinations of the pairs $(q,b)$ retain (2). The determinant on the pencil of maps $x\mapsto P(x)b$ therefore gives a choice with $q\notin N$ and singular map. For this choice the [kernel lemma](../RegularKernel40.lean#L138), under the cyclic action, data and rectangular bound, gives

$$
\ker(x\mapsto P(x)b)=Kv,\qquad v\ne0.
$$

Its proof rules out a larger kernel by taking a two-dimensional invariant subspace inside it and applying the [exclusion of supported lifts on a plane](../RegularSupport40.lean#L216). Since $Kv$ is an ideal for $\circ$, $\operatorname{im}P(v)=K\tau(v)$, with $P(v)\tau(r)=\tau(v)$. For $f(v)=0$ write $P(v)d'=k\tau(v)$ in (2). Subtract $kw$ from $y$ and $k\tau(r)$ from $d'$. This preserves (2) and gives

$$
P(v)d'=0,\qquad m(v)y=0,
$$

the second equality following because all rows of $C_v$ vanish.

## The final rank contradiction

Let $G=\{i:m(v)_i=0\}$ and $\mathcal T=\{C:\gamma(C)\text{ is supported on }G\}$. By [test_two](../RegularSupport40.lean#L166), $\dim\mathcal T\ge2$, since $q\notin N$ and every $f\in v^\perp$ has a lift in (2) supported on $G$. We claim that the span of the rows of $\mathcal T$ has dimension at most two.

Indeed write $P(v)t=(t\cdot p)\tau(v)$ with $p\ne0$. The response identity gives $B_{z'}(v)=p\,\rho_r(\tau(v))(z')^{\mathsf T}$. The row factors fill $\eta^\perp$, since $z'\mapsto m(v)z'$ is injective on $Z_*\subseteq B_0$ and $z_*=3$. Writing $\beta(B)_i=\operatorname{tr}(V_i B)$, vanishing on $G$ gives $V_i p\in K\eta$ there [by column_onto](../RegularColumn40.lean#L46). The [image estimate](../RegularImage40.lean#L100) under our polar genericity, data and rectangular bound applies to exactly these conditions and proves the claim.

Since $x\mapsto P(x)b$ has rank three, choose $\ell\in V^*$ annihilating those rows with $h(x)=\ell(P(x)b)$ nonzero as a form. Set

$$
\mathcal B_d(x,t)=\ell(P(t)P(x)d).
$$

These forms are symmetric. For $f\in v^\perp$ and adjusted $y,d'$ as above, if $f(x)=0$ then $C_x\in\mathcal T$. Thus $\mathcal B_{d'}(x,t)=-f(t)h(x)$. In fact for every nonzero such $f$,

$$
\mathcal B_{d'}(x,t)=-f(t)h(x)-f(x)h(t).
$$

To see this, fix $t$ and choose $g\in v^\perp$ independent of $f$ with $g(t)=0$. Choose $u$ with $f(u)=g(u)=1$. Subtract the lifts for $f,g$ and apply the preceding row identity to $f-g$ at $u$. The term from the lift of $g$ at $(u,t)$ equals $-h(t)$ by symmetry. This gives the formula at $u$, hence everywhere by decomposing $x$ along $Ku+\ker f$. See [Edge.identity](../RegularEdge40.lean#L114).

As $f$ runs over $v^\perp$ the right sides span three dimensions. Indeed if the form vanishes, choose $u$ with $h(u)=1$. Evaluation at $(u,u)$ gives $2f(u)=0$, then evaluation at $(u,t)$ gives $f(t)=0$. The forms lie in the image of $d\mapsto\mathcal B_d$ on $\ker P(v)$, itself three-dimensional. Thus this map is injective there and the images coincide [by fills](../RegularDone40.lean#L106). In particular $b\in\ker P(v)$ gives $\mathcal B_b$ of the displayed form for some $f$.

For $x\in\ker f\cap\ker h$ we have $\mathcal B_b(x,t)=0$ for every $t$. Commutativity gives $P(x)b\in\ker P(v)$, and the multiplication law gives

$$
\mathcal B_{P(x)b}(y,t)=\mathcal B_b(x,t\circ y)=0.
$$

Injectivity forces $P(x)b=0$. Hence $\ker f\cap\ker h\subseteq Kv$, impossible since the intersection has dimension at least two. This [excludes regular evaluation](../RegularDone40.lean#L157) and completes the proof for $z=3$.

---

Continue to [Chapter 12. Completing the proof](conclusion.md).
