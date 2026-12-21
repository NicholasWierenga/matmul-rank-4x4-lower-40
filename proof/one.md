# Excluding a rank-one full column map

[Contents](README.md) · [Previous chapter](four.md) · [Next chapter](pole.md) · [PDF](rank40.pdf)

Work over the uncountable algebraically closed field $K$ of characteristic zero. Assume the [Narrow hypotheses](../NarrowThree40.lean#L22), namely the normalized [data](../Setup39.lean#L62) of length $39$ with $z=4$ on the chosen open set of hyperplanes, the rectangular bound $33$ for $\langle 3,4,4\rangle$, and

$$
z_*=\dim(B_0:M_*)=4,\qquad t_*=\dim H=3.
$$

Write $U_i,V_i,W_i$ for the three coefficient matrices at $i\in I$, so that $\alpha_i(A)=\operatorname{tr}(U_iA)$, and similarly for $\beta_i,\gamma_i$. We use the cyclic identities

$$
BA=\sum_i\alpha_i(A)\beta_i(B)W_i,\quad
CB=\sum_i\beta_i(B)\gamma_i(C)U_i,\quad
AC=\sum_i\gamma_i(C)\alpha_i(A)V_i.
$$

There is one additional genericity condition on $\eta$. For every $G\subseteq I$ and each of the four coordinates $b$, put

$$
L_{G,b}(\theta)=\sum_{i\in G}(W_iU_i\theta)_b V_i.
$$

We assume that $L_{G,b}(\eta)=0$ implies $L_{G,b}=0$ as a linear map. This is [Global.Generic](../OneGeneric40.lean#L19). One avoids the kernels of the finitely many nonzero maps in this list. The condition survives the normalization $U_i\mapsto c_i^{-1}U_i$, $W_i\mapsto c_iW_i$ since each $W_iU_i$ stays fixed. See [generic_open](../OneGeneric40.lean#L22) and [scale](../OneGeneric40.lean#L41).

**Theorem.** Under these hypotheses every nonzero $T_h\in H$ has rank at least two.

The proof of [no_rank_one](../OneGlobal40.lean#L171) studies the kernel of a hypothetical rank-one map. Passing to this particular hyperplane can make some coordinates disappear. We will count both the extra freedom obtained by deleting those coordinates and the restrictions on extending a word back to all four row directions.

## The pencil on the kernel

We write arguments of full maps as rows and their values as columns, using the dot product for duality. Suppose $T^\circ\in H$ has the form $T^\circ(v)=(vp)s$ with $p,s\ne0$. Choose a row $t$ with $tp=1$. Parametrize $p^\perp$ by $u\mapsto uJ$ for $u\in X=K^3$, where $J$ has three independent rows. Then $\ker J=Kp$ on columns. We write

$$
m_p(u)=m(uJ),\qquad M_p=m_p(X).
$$

The generic hyperplane used to define $z$ need not be $p^\perp$.

Complete $T^\circ$ to a basis $T^\circ,T',T''$ of $H$. At every nonzero row $v$, the values of $H$ span at least two dimensions by [full_evaluation](../ThreeFull40.lean#L37). On $p^\perp$ the first basis map vanishes. Thus every nontrivial linear combination of $u\mapsto T'(uJ)$ and $u\mapsto T''(uJ)$ is injective. This is the pencil constructed in [make](../OnePencil40.lean#L42).

Write $S_n$ for the binary forms of degree $n$. By [canonical_blocks](../Blocks.lean#L61), an injective pencil of this size over an algebraically closed field admits bases in which the two maps $X\to V$ are multiplication by the two variables from $S_2$ to $S_3$. Equivalently, the transposed maps take the first and last three entries of a four-vector. The intersection of all pencil images is zero, since a nonzero cubic cannot be divisible by every linear form. Choose a nonzero $T\in\operatorname{span}\{T',T''\}$ with $s\notin T(p^\perp)$. At least one of $T(t)$ and $(T+T^\circ)(t)$ lies outside this three-space. Hence $H$ contains an invertible map.

We use [Narrow.vanish](../VanishFull40.lean#L67), which says that under the Narrow hypotheses the presence of an invertible member of $H$ forces

$$
D_*=(N:M_*)=0. \tag{1}
$$

Indeed, a nonzero word $w$ in this conductor would define matrices $C(v)$ by $\gamma(C(v))=m(v)w$. The [radical bound](../FiveThree40.lean#L166) in an admissible normalized chart from the open set gives $\dim\ker C\le1$. This bound transfers to the current normalization because the further rescaling $m\mapsto c^{-1}m$, $\gamma\mapsto c\gamma$ sends $w$ to $c^2w$ and preserves $C$ by [first_scale](../ScaleFirst40.lean#L26). The cyclic identities give $uC(v)=vC(u)$ and $C(u)T_h(v)=C(v)T_h(u)$ for every $h$, by the same exchange of factors used below for punctured words. For an invertible member $T$, each $A_h=T^{-1}T_h$ therefore satisfies

$$
C(A_hu)T(v)=C(u)T(A_hv).
$$

Thus $A_h$ can be moved between any two arguments of the symmetric trilinear form $xC(u)T(v)$. If $\ker C$ is a line it is invariant under all $A_h$. If $\ker C=0$, moving two operators to separate arguments and back in reverse order shows that they commute. Either way there is a common eigenvector over $K$, contradicting the evaluation bound. See [central](../Commuting40.lean#L42) and [no_cubic](../VanishFull40.lean#L42).

## Deleting the zero coordinates

Let $G=\{i:m_p(u)_i=0\text{ for all }u\}$, $k=|G|$, and let a bar denote restriction to $I\setminus G$. On $G$ we have

$$
m(v)_i=(vp)\lambda_i,\qquad \lambda_i=m(t)_i,\qquad U_i\eta=\lambda_i p.
$$

Because $\mathbf1\in M_*$, all $\lambda_i$ on $G$ are equal and nonzero. If the $U_i$ on $G$ are not all equal, each has image in $Kp$. Indeed the direction condition in [Prepared](../Direction.lean#L140) makes $U_i\theta,U_j\theta$ dependent for every $\theta$ whenever they are dependent at $\eta$. Two distinct such maps agreeing at a nonzero value have images in that line by [common_columns](../Direction.lean#L50). Apply this to each index and one with a different matrix.

The rectangular bound has two consequences for length $39$ with nonzero terms. At most three first coefficient matrices are proportional to one fixed matrix, and at most two have image in one fixed line, by [proportional_three](../Multiplicity39.lean#L100) and [line_two](../SharpLines40.lean#L14). Consequently $k\le3$, and $k=3$ requires all $U_i$ on $G$ to coincide. We call $G$ *aligned* if $\operatorname{im}W_i\subseteq Ks$ for all $i\in G$. Applying the line bound after cyclic rotation gives $k\le2$ in this case.

On the remaining coordinates we take the conductor after restriction. Use the local notation

$$
a=\dim(M_pB_0),\qquad c=\dim(M_pN),\qquad
D_p=(\bar N:\bar M_p),\qquad d_p=\dim D_p.
$$

Both products are supported off $G$, so restriction preserves their dimensions. Membership in $D_p$ requires matching the products with words of $N$ only off $G$. To bound $c$, consider the space of maps

$$
v\longmapsto \sum_i y_i m(v)_i W_i,\qquad y\in K^I.
$$

It has dimension at most $25$ by [narrow_dual](../OnePencil40.lean#L93). In detail, $B_0$ lies in the kernel by the first cyclic identity, giving $39-12=27$. The exclusions [no_dual_27](../NoDual27.lean#L67) and [no_dual_26](../NoDual26.lean#L106) apply to the normalized data with the rectangular bound because the dimension of the column space in those lemmas is $t_*=3<z_*=4$ by [three_equal](../ThreeFull40.lean#L33).

For $z'\in (B_0:M_*)$ write $\beta(B_{z'}(v))=m(v)z'$. Recall that $H$ is spanned by $v\mapsto B_{z'}(v)b$ for columns $b$. Taking $y=z'\alpha(bq)$ for any row $q$ gives the map $v\mapsto B_{z'}(v)bq$. Thus all four dimensions of $v\mapsto T^\circ(v)q$ disappear upon restriction to $p^\perp$. The restricted space has dimension $c$, since its kernel in $K^I$ is $(M_pN)^\perp$ by trace duality. Hence

$$
c\le21,\qquad c=21\ \Longrightarrow\ G\text{ is aligned}. \tag{2}
$$

Indeed at equality the lost space consists exactly of those four dimensions. For $i\in G$ the map $v\mapsto m(v)_iW_i$ belongs to it. Evaluation at $t$ gives the asserted image inclusion. This proves [dual_cut](../OneLabels40.lean#L99).

The map $C\mapsto\overline{\gamma(C)}$ is injective. Indeed for a nonzero $C$ in its kernel all $AC$ would lie in the span of the $k$ matrices $V_i$ on $G$, whereas the products $AC$ span a space of dimension $4\operatorname{rank} C\ge4$. Thus $\dim\bar N=16$. Also $\dim\bar M_p=3$, and $\bar M_p$ contains a word with no zero coordinate by avoidance of finitely many proper hyperplanes. Finally $\bar B_0\subseteq(\bar M_p\bar N)^\perp$ by the cyclic identities and $B\eta=0$.

We use the conductor estimate [normalize](../OneRefined40.lean#L47). For subspaces $P,Q,B$ on $n$ coordinates, if $\dim P=3$, $\dim Q=16$, $P$ contains a word with no zero coordinate and $B\subseteq(PQ)^\perp$, then, with $d'=\dim(Q:P)$ and $c'=\dim(PQ)$,

$$
48\le d'+2c',\qquad 96+\dim(PB)\le 2d'+3c'+n.
$$

For a direct proof, temporarily divide $P$ by the chosen word and multiply $Q$ by it. This preserves $PQ$, scales the conductor by the square of that word and preserves $\dim(PB)$. Write $P=\langle 1,x,y\rangle$, $L=PQ$ and $E'=L/Q$. Coordinatewise multiplication gives a complex

$$
Q \longrightarrow E'\oplus E' \longrightarrow K^n/L,\qquad
q\longmapsto (xq,yq),\qquad (a',b')\longmapsto ya'-xb',
$$

with entries taken modulo the indicated spaces. The first map has kernel $(Q:P)$, so the second has rank at most

$$
\delta=2(c'-16)-(16-d')=d'+2c'-48.
$$

In particular $\delta\ge0$. The two components of the transpose of the second map take $L^\perp$ to $Q^\perp/L^\perp$ by multiplication by $y$ and $-x$ modulo $L^\perp$. Each component has rank at most $\delta$, giving

$$
\dim(PB)\le\dim(PL^\perp)\le n-c'+2\delta.
$$

This proves the second inequality. Applying both to $\bar M_p,\bar N,\bar B_0$ with $n=39-k$ gives the [punctured bounds](../OnePuncture40.lean#L111)

$$
d_p\ge48-2c\ge6,\qquad 57+a+k\le2d_p+3c. \tag{3}
$$

## A space of Hankel matrices

For $w\in D_p$ define $C_w(u)$ uniquely and bilinearly by

$$
\overline{\gamma(C_w(u))}=\overline{m_p(u)}\,w.
$$

The product $\gamma(C_w(u))m_p(v)$ is symmetric in $u,v$ on all coordinates, since it vanishes on $G$. Summing against the $V_i$ gives $\eta(vJ)C_w(u)=\eta(uJ)C_w(v)$. Multiplying first by $z'\in(B_0:M_*)$ and summing against the $U_i$ gives the corresponding exchange with $B_{z'}$. Thus, writing $Y_w(u)=JC_w(u)$,

$$
vY_w(u)=uY_w(v),\qquad
C_w(u)T_h(vJ)=C_w(v)T_h(uJ).
$$

Let $\mathcal B$ be the span of all $Y_w(u)$ in the space $\mathcal C$ of $3\times4$ matrices. Applying both symmetries to $uY_w(x)T_h(vJ)$ shows that

$$
uCT_h(vJ)=vCT_h(uJ)\qquad(C\in\mathcal B).
$$

In the pencil bases the first three and the last three columns of $C$ therefore form symmetric matrices. Their overlap makes $C$ Hankel, with entries $c_{i+j}$ for $0\le i\le2$, $0\le j\le3$. See [common](../OneHankel40.lean#L88) and [reads](../HankelRead.lean#L29).

The prolongation $\mathcal B^{(1)}$ consists of linear $Y:X\to\mathcal B$ with $vY(u)=uY(v)$. It contains the image of $w\mapsto Y_w$. We use the technical [puncture_kernel](../PunctureKernel40.lean#L821) lemma. Under Narrow, for $p\ne0$ and $G$ defined as above, a space of words $w$ zero on $G$ has dimension at most three if for every such $w$ and $v\in p^\perp$ there is a row $x$ with $\gamma(px)=m(v)w$ off $G$. This applies to the kernel of $w\mapsto Y_w$ after extending words by zero, since $JC_w(u)=0$ makes $C_w(u)$ of the form $px$. Hence

$$
\dim\mathcal B^{(1)}\ge d_p-3\ge3. \tag{4}
$$

## Reading the punctured words

Let $F$ be the three-space of rows $f$ satisfying $f\eta=0$. Define a linear map $\rho$ on the remaining coordinates with values in $\operatorname{Hom}(F,\mathcal C)$ by

$$
u\rho(y)(f)=f\sum_{i\notin G}m_p(u)_i y_iV_i.
$$

Pairing the row on the right with a column $b$ gives the pairing of $y$ with $\overline{m_p(u)\beta(bf)}$. Such $bf$ span the matrices killing $\eta$. Thus $\ker\rho=(\bar M_p\bar B_0)^\perp$ contains $\bar N$, and $\mathcal W=\operatorname{im}\rho$ has dimension $a$. Write $e_u Q$ for the map $f\mapsto uQ(f)$. For $u\ne0$ the map $e_u:\mathcal W\to\operatorname{Hom}(F,V^\vee)$ is onto. Its rank is $\dim(m_p(u)B_0)=12$ by the absence of zero divisors between $M_*$ and $B_0$. See [price_eq](../OneRead40.lean#L96) and [onto](../OneRead40.lean#L104).

In addition,

$$
\mathcal P=\operatorname{Hom}(F,\mathcal B)\subseteq\mathcal W.
$$

Indeed for a column $\theta$ choose $\lambda$ so that $A=\theta(uJ)-\lambda\eta t$ satisfies $\alpha_i(A)=0$ throughout $G$. This is possible because the $U_i$ there either coincide or all have image in $Kp$, and the $\lambda_i$ are equal and nonzero. Put $y=\overline{\alpha(A)}w$. For every $v\in X$ the cyclic identity gives

$$
v\rho(y)(f)=fAC_w(v)=(f\theta)uY_w(v)=(f\theta)vY_w(u).
$$

These maps $f\mapsto(f\theta)Y_w(u)$ span $\mathcal P$, proving [pure](../OnePure40.lean#L95).

The remaining row $t$ gives a map $\sigma(w)=\overline{m(t)}w$ on $D_p$. Set

$$
\mathcal R=\rho\sigma(D_p),\quad \ell=\dim\mathcal R,\qquad
\Delta(w)=\sigma(w)\bmod\bar N,\quad j=\dim\ker\Delta.
$$

Since $\rho$ factors through the quotient by $\bar N$, its induced kernel there has dimension $39-k-16-a$. Inside this kernel lies the kernel of the restriction to $\operatorname{im}\Delta$, of dimension $d_p-j-\ell$. Thus [compare](../OneDelta40.lean#L104) gives

$$
a+d_p+k\le23+\ell+j. \tag{5}
$$

Let $\Phi:K^G\to\operatorname{Mat}_4(K)$ send $b$ to $\sum_{i\in G}b_iV_i$, and set

$$
r=\operatorname{rank}\Phi,\qquad
\mathcal A=\{f\mapsto fB:B\in\operatorname{im}\Phi\},\qquad h=\dim\mathcal A.
$$

Then $h\le r\le k$, and $r\ge1$ if $k>0$. Define $\mu_w(u)_i=\lambda_i\gamma_i(C_w(u))$ on $G$. Splitting the formula for $\eta tC_w(u)$ into the two sets of indices and multiplying on the left by $f$ gives

$$
u\rho(\sigma(w))(f)=-f\Phi(\mu_w(u)).
$$

In particular $e_u\mathcal R\subseteq\mathcal A$ for every $u$ by [residual_row](../OneDelta40.lean#L79).

## Extending across the deleted coordinates

For $w\in\ker\Delta$, choose $C_0$ with $\overline{\gamma(C_0)}=\sigma(w)$. The difference

$$
m(t)\gamma(C_w(u))-m_p(u)\gamma(C_0)
$$

is supported on $G$, where its entries are $\mu_w(u)$. It is orthogonal to $B_0$ since both products lie in $M_*N$. The [triples condition](../TripleOpen.lean#L17) lets us match every $\beta(B)$ on up to three coordinates by a word of $B_0$. Hence the difference is orthogonal to every $\beta(B)$, so $\Phi(\mu_w(u))=0$.

If $\mu_w=0$, extend $w$ on $G$ by $\gamma_i(C_0)/\lambda_i$. Its products with $m(t)$ and every $m_p(u)$ now belong to $N$, so (1) makes the extension zero. Thus $\ker\Delta$ injects into $\operatorname{Hom}(X,\ker\Phi)$ and

$$
j\le3(k-r). \tag{6}
$$

We need the stronger conclusion $j=0$ if $k=3$ or $G$ is aligned. When the $U_i$ on $G$ coincide, the $V_i$ there are independent by [beta_match](../FourCount40.lean#L63). A dependence would let us eliminate a summand, contradicting the square bound $39$. This treats $k=3$ and leaves only an aligned pair with distinct $U_i$.

For this pair, $\operatorname{im}U_i\subseteq Kp$. Multiply the difference $m(t)\gamma(C_w(u))-m_p(u)\gamma(C_0)$ by $z'\in(B_0:M_*)$, sum against the $U_i$ and multiply on the left by any $v\in p^\perp$. Since $v$ kills the two remaining matrices, we get $vC_w(u)B_{z'}(t)=vC_0B_{z'}(uJ)$. Taking columns gives

$$
vC_w(u)T_h(t)=vC_0T_h(uJ)
$$

for all full column maps by linearity. Taking $T_h=T^\circ$ gives $C_w(u)s=\xi p$ for some $\xi\in K$. Since $W_i=sq_i$ for rows $q_i$, we obtain

$$
\xi W_iU_i\eta=\lambda_i\gamma_i(C_w(u))s=\mu_w(u)_i s.
$$

If $\xi=0$ this gives $\mu_w(u)=0$. Otherwise $\Phi(\mu_w(u))=0$ gives $L_{G,b}(\eta)=0$ for every $b$. Genericity gives $L_{G,b}(\theta)=0$ for every $\theta$. The two distinct $U_i$ have image $Kp$ and agree at a nonzero value at $\eta$, so their defining linear forms are independent. For either index $i$ choose $\theta$ with $U_i\theta=U_i\eta$ and the other value zero. Since $V_i\ne0$, the equations for $L_{G,b}$ give $W_iU_i\eta=0$. Thus $\mu_w=0$. This proves [no_missing](../OneGlobal40.lean#L99), using [equation](../OneEquation40.lean#L150) and [pair_zero](../PairZero40.lean#L190).

## The Hankel dimension bound

We prove the estimates of [Hankel.budget](../HankelBudget40.lean#L241) in the present notation,

$$
a\ge18,\qquad \ell+18\le 2h+a,\qquad
a=18,\ 1\le h\le2\ \Longrightarrow\ \ell<2h. \tag{7}
$$

Identify a Hankel matrix $C$ with a functional on $S_5$ via its six entries on successive antidiagonals. The row $uC$ acts on $q\in S_3$ by $C(uq)$ for $u\in S_2$. Put $L=\mathcal B^\perp\subseteq S_5$. For $Y\in\mathcal B^{(1)}$, the entry with indices $i,j,k$ in its three arguments depends only on $i+j+k$. Indeed the Hankel condition allows a unit of degree to move between the last two indices, and symmetry exchanges the first two. These moves connect all triples of a given sum within the bounds $2,2,3$. Thus $Y$ gives a functional on $S_7$ annihilating $S_2L$, and (4) gives $\dim S_2L\le8-3=5$, as in [model](../HankelModel40.lean#L271).

It follows that $L\subseteq b_1b_2b_3 S_2$ for nonzero linear forms $b_i$, possibly repeated. Here is a direct proof of [factor](../HankelCubicDivisor40.lean#L43). For any two nonzero quintics in $L$ their three-dimensional spaces of quadratic multiples intersect nontrivially. Their least common multiple therefore has degree at most seven, so they have a common factor of degree at least three. Fix one nonzero quintic and choose a nonzero member of $L$ attaining the minimum multiplicity of each factor of the fixed quintic simultaneously, by avoiding finitely many proper subspaces. Their greatest common divisor then divides all of $L$. It splits over $K$, so we may take any three of its linear factors with multiplicity. If $L=0$, any nonzero cubic works.

Call $u\ne0$ good if $\dim\ker(C\mapsto uC\text{ on }\mathcal B)\ge2$. Every product $b_ib_j$ with $i\ne j$ is good. Indeed $L\subseteq uS_3$, so this kernel is the annihilator of $uS_3$ in $S_5^\vee$, of dimension two.

We also need $\dim(\mathcal R\cap\mathcal P)\le h$. For any row subspace $D'\subseteq V^\vee$ of dimension at most three, the Hankel matrices with rows in $D'$ annihilate $S_2(D')^\perp$. Since $(D')^\perp\ne0$, this product has dimension at least $\dim(D')^\perp+2$ by taking a basis of distinct leading degrees in one affine variable and adjoining the two higher shifts of the largest degree. Thus the space of such matrices has dimension at most $\dim D'$. Now evaluate $\mathcal R\cap\mathcal P$ and $\mathcal A$ at an $f$ with $\mathcal A(f)\ne0$. The former image has rows in $\mathcal A(f)$ and hence dimension at most $\dim\mathcal A(f)$. Apply the same argument to the two evaluation kernels, inducting on $h\le3$. At $h=0$ every row vanishes. This proves [small_at](../HankelBudget40.lean#L44).

For good $u$, $\mathcal P\cap\ker e_u$ has dimension at least $3\cdot2=6$, whereas $\mathcal W\cap\ker e_u$ has dimension $a-12$ by surjectivity. This gives $a\ge18$. Adding $\mathcal R\cap\ker e_u$ to $\mathcal P\cap\ker e_u$ inside the latter kernel gives

$$
a-12\ge6+(\ell-h)-\dim(\mathcal R\cap\mathcal P)\ge6+\ell-2h.
$$

Suppose $a=18$ and $\ell=2h>0$. For every good $u$ equality forces

$$
\mathcal W\cap\ker e_u\subseteq\mathcal P,\qquad
\mathcal R\cap\ker e_u=\mathcal R\cap\mathcal P,\qquad
e_u\mathcal R=\mathcal A.
$$

In particular $\dim(\mathcal R\cap\mathcal P)=h$. Any member of $\mathcal A$ taking values in $u\mathcal B$ lifts through $e_u$ both to $\mathcal R$ and to $\mathcal P$ by a linear section. The lifts differ by an element of $\mathcal W\cap\ker e_u$, so the first lift lies in $\mathcal R\cap\mathcal P$ and its evaluation is zero. This is [no_hit](../HankelBudget40.lean#L176).

Let $\mathcal L\subseteq\mathcal B$ span the values of maps in $\mathcal R\cap\mathcal P$. It is nonzero, yet $u\mathcal L=0$ for every good $u$. Moreover if $v\mathcal L\subseteq u\mathcal B$ for good $u$, then $v\mathcal L=0$ by the preceding paragraph applied to $e_v$ of those maps.

To see the contradiction, take $u=b_1b_2$. The annihilator of $u\mathcal B$ consists of cubics $q$ with $uq\in L$, hence $q=b_3w$ with $w\in S_2$. For any linear form $x$ and $C\in\mathcal L$,

$$
C(b_1xq)=C(b_1b_3 xw)=0
$$

because $b_1b_3$ is good. Therefore $(b_1x)\mathcal L\subseteq u\mathcal B$, forcing $(b_1x)\mathcal L=0$. Now use $u=b_2b_3$. The corresponding cubics are multiples of $b_1$, so the same test gives $(xy)\mathcal L=0$ for every pair of linear forms $x,y$. These products span $S_2$, contradicting $\mathcal L\ne0$. This proves strictness, including the repeated-factor cases of [overlap](../HankelDone40.lean#L279).

## The final count

Put $b=a-18\ge0$ and $q=21-c\ge0$. From (3), (5) and (7),

$$
12+b+k+3q\le2d_p,\qquad d_p\le5-k+2h+j.
$$

Consequently $2+b+3k+3q\le4h+2j$. If $k=0$, then $h=j=0$, which is impossible.

If $q=0$, (2) gives alignment, hence $k\le2$ and $j=0$. Since $h\le k$, we need $2+b\le k$. This forces $k=h=2$ and $a=18$. The displayed inequalities now give $d_p=7$, so (5) requires $\ell\ge4$. Strictness in (7) gives $\ell<4$.

Finally let $q\ge1$. At $k=3$ we have $j=0$, requiring $14\le4h\le12$. For $1\le k\le2$, (6) and $1\le r\le k$ give

$$
5+3k\le4h+2j\le4r+6(k-r)\le6k-2,
$$

which requires $3k\ge7$. This exhausts the possibilities in [count](../OneGlobal40.lean#L118) and excludes the proposed rank-one member.

---

Continue to [Chapter 7. Finding a plane of evaluations](pole.md).
