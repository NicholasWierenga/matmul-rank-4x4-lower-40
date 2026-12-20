# A plane of evaluations on a generic hyperplane

[Contents](README.md) · [Previous chapter](one.md) · [Next chapter](stability.md) · [PDF](rank40.pdf)

Assume the remaining case [Narrow](../NarrowThree40.lean#L18) and the rank condition [NoLine](../NarrowThree40.lean#L26). Thus we have the length-$39$ [data](../Setup39.lean#L58) with a nonempty [window](../Window.lean#L11) $S$ of centers at $z=4$, the rectangular lower bound of $33$ in its cyclically equivalent form $\langle 4,3,4\rangle$, and

$$
z_*=4,\qquad \dim H=3,\qquad
\operatorname{rank} T_h\ge 2\quad (0\ne h\in H).
$$

Here $H$ is the space of full column maps, $T_h$ is its action on $V=K^4$, and $K$ is uncountable, algebraically closed and of characteristic zero. Put $E_x=\{T_hx:h\in H\}$. In this chapter $E$ will denote an evaluation plane and $\alpha$ a linear form on $H$. We use $m$ for the row word and identify $V$ with $V^*$ by the dot product.

Our aim is to find $0\ne y\in U=\ker f$ with $\dim E_y=2$ and a nonzero $i\in H$ satisfying $T_i(U)\subseteq E_y$. The main difficulty is to obtain these together with a factorization of one row of the operators, compatible with both $y$ and $i$.

## Choosing the hyperplane

The system $T$ is [Physical](../NoCompression40.lean#L60). This means that $\dim H=3$, the parameterization $h\mapsto T_h$ is injective, and

$$
\dim E_x\ge 2\quad(x\ne0).
$$

For the last assertion, at fixed $x\ne0$ send $w\in Z_*$ to the matrix $B$ with $\beta(B)=m(x)w$ and $B\eta=0$. This is injective. Indeed $1\in M_*$ gives $w\in B_0$, and $m(x)\ne0$ by injectivity of the first coefficient map and $\eta\ne0$. The preparation excludes a zero product of nonzero elements of $M_*$ and $B_0$. Every column of $B$ lies in $E_x$ by the definition of the full maps. Such matrices factor through $V/K\eta$, so $4=\dim Z_*\le 3\dim E_x$. See [occupied](../Occupied.lean#L16) and [full_evaluation](../ThreeFull40.lean#L33).

Fix a basis of $H$ and let $C_T$ consist of the entries of the three corresponding matrices. Write

$$
\mathcal R=\{F:H\to V\text{ linear}\mid T_hF(g)=T_gF(h)\text{ for all }h,g\},
\qquad P_f:\mathcal R\to H^*,\quad F\mapsto f\circ F.
$$

A [typical](../ThreeSym40.lean#L22) $f$ maximizes the rank of $P_f$ among all covectors and is [free over](../Differentials40.lean#L73) $C_T$. Freeness means that for each $q\in V^*$ there is a $\mathbb Q$-derivation of $K$ killing $C_T$ with $f'=q$, where primes denote coordinatewise derivatives. With $h'$ computed in the fixed basis, the product rule gives

$$
(T_hx)'=T_{h'}x+T_hx'
$$

by [motion](../PhysicalDiff40.lean#L30). In particular, a parameter chosen after $f$ may have nonzero derivative.

For any prescribed finite $C\subset K$, choose $f\in S$ maximizing the rank of $P_f$ and free over $C_T\cup C$. Indeed, the locus of maximal rank contains a nonempty set open along lines by [peak_live](../Highest40.lean#L34). Through each of its points every line has only finitely many exceptions. The same holds for $S$, so the two sets meet by taking the line joining a point of each. Apply [free_open](../Differentials40.lean#L76) to the intersection. This is the choice in [Narrow.attainment](../NarrowThree40.lean#L41). Since $f$ is a [center](../Centers.lean#L11), it is nonzero.

## Rank on the section

We use two elementary facts about linear families of maps. First, if $A$ has maximal rank in such a family, every member $B$ sends $\ker A$ into $\operatorname{im} A$. In bases displaying an identity block of size $\operatorname{rank} A$ in $A$ and zeros elsewhere, enlarge that block by one row and one column. The coefficient of $t$ in the corresponding minor of $A+tB$ is the added corner entry of $B$, hence zero. See [tangent](../NoCompression40.lean#L14). Second, for a family $X\to Y$ linear in at least two parameters, with $0<\dim X$ and $\dim Y\le\dim X$, some nonzero parameter gives a map with nontrivial kernel. In the square case restrict the determinant to a two-dimensional parameter subspace and use algebraic closure. This is [some_singular](../ConcurrentDrop40.lean#L18).

We claim that

$$
\operatorname{rank}(T_h|_U)\ge 2\quad(0\ne h\in H).
$$

Otherwise $T_h$ has rank two and its kernel $L$ is a plane contained in $U$. Write $f=\lambda T_h$ for some $\lambda\in V^*$. Put $A=\{g\in H:T_gL\subseteq\operatorname{im}T_h\}$. Given any $q\in V^*$, take $f'=q$. Differentiating $T_hx=0$ and $f(x)=0$ for $x\in L$ gives

$$
T_{h'}x=-T_hx',\qquad \lambda T_{h'}x=-f(x')=q(x).
$$

Thus $h'\in A$, and $g\mapsto \lambda T_g|_L$ maps $A$ onto $L^*$ with $h$ in its kernel. Hence $\dim A\ge 2+1=3$, so $A=H$. On a complement of $Kh$ in $H$ the maps $L\to\operatorname{im}T_h$ now have a singular member $T_g|_L$ with $g\ne0$. At a nonzero kernel vector both $g$ and $h$ vanish under evaluation, contradicting $\dim E_x\ge2$. This proves [Physical.preserve_two](../RankMotion40.lean#L94), including for moving $h$.

## The upper bound of three symmetrizers

We first show $\dim\mathcal R\le3$, following [Physical.inverse_size](../InverseSize40.lean#L29). Take $T_e$ of maximal rank. Its rank is at least three. Otherwise it has rank two and maximality implies $T_g(\ker T_e)\subseteq\operatorname{im}T_e$ for every $g$. Applying the preceding singular member argument on a complement of $Ke$ gives a contradiction. Hence $L=\ker T_e$ has dimension at most one.

Evaluation $F\mapsto F(e)$ on $\mathcal R$ is injective. If $F(e)=0$, then $F(H)\subseteq L$, so $E_{F(h)}=T_hF(H)$ has dimension at most one for every $h$. Thus $F=0$. If $\dim\mathcal R\ge4$, evaluation is an isomorphism onto $V$. Let $F_x$ denote the unique member with $F_x(e)=x$ and set $J_hx=F_x(h)$. Then

$$
J_e=1,\qquad T_eJ_h=T_h,\qquad
T_e(J_hJ_g-J_gJ_h)=T_hJ_g-T_gJ_h=0.
$$

For $0\ne x\in L$, the map $h\mapsto J_hx$ is injective. Indeed $J_hx=0$ implies $T_hx=0$, so $h\in Ke$ by $\dim E_x\ge2$, and then $J_ex=x$ forces $h=0$.

We use the common eigenvector lemma [almost](../Almost40.lean#L15), whose detailed proof is in Lean. Over an algebraically closed field of characteristic zero, a linear family $J:H\to\operatorname{End}(K^4)$ with $\dim H=3$ containing the identity has a common eigenvector if all commutators have image in a fixed subspace of dimension at most one and evaluation is injective at every nonzero point of that subspace. We have just checked these hypotheses for $L$. At a common eigenvector $x$, $E_x\subseteq K T_ex$, a contradiction. This proves the bound on $\mathcal R$.

Now suppose an injective $F\in\mathcal R$ lands in $U$. Since $F\in\ker P_f$, maximal rank forces $P_q(F)\in\operatorname{im}P_f$ for all $q$. These values fill $H^*$ by injectivity of $F$, so $\dim\mathcal R\ge3+1$, a contradiction. This is [Physical.no_inverse](../Highest40.lean#L48).

Consequently the only linear $A:U\to H$ with

$$
T_{Ax}y=T_{Ay}x\qquad(x,y\in U)
$$

is zero. An isomorphism would have an inverse of the forbidden kind. If $0\ne y\in\ker A$, then $\operatorname{im}A$ lies in the kernel of evaluation at $y$ and has dimension at most one. For any $x$ with $Ax\ne0$, the displayed identity would give $\dim T_{Ax}(U)\le1$. See [Physical.no_relation](../ThreeSym40.lean#L37).

Consider the space of [symmetrizers](../SymmetrySize40.lean#L13)

$$
G=\{F:U\to V^*\text{ linear}\mid F(x)(T_hy)=F(y)(T_hx)
\text{ for all }h\in H,\ x,y\in U\}.
$$

In a basis $u_1,u_2,u_3$ of $U$ the map

$$
A\longmapsto
\big(T_{Au_j}u_k-T_{Au_k}u_j\big)_{(i,j,k)\ \mathrm{cyclic}}
$$

from $\operatorname{Hom}(U,H)$ into $V^3$ is injective by the preceding paragraph. Every triple $(F(u_i))_i$ for $F\in G$ annihilates its image, since the terms cancel in pairs by symmetry. Thus $\dim G\le12-9=3$ as in [Physical.three_sym](../ThreeSym40.lean#L75).

## What the first conductor supplies

For our $f$, the center condition gives a [ready chart](../Ready.lean#L18) after rescaling by a list $c$ of units. The rows of its matrix $J$ give an [isomorphism](../RawCenter.lean#L54) $K^3\to U$, $x\mapsto xJ$. We write the chart formulas directly on $U$. In the chart normalization

$$
\widetilde m=c^{-1}m,\qquad \widetilde\gamma=c\gamma,\qquad
\widetilde\beta=\beta,\qquad \widetilde Z=cZ,\qquad \widetilde D=c^2D,
$$

with coordinatewise scaling and $\widetilde M=\widetilde m(U)$. Indeed $\widetilde m(x)c w=m(x)w$ and $\widetilde m(x)c^2 w=c\,m(x)w$. In particular $\dim\widetilde Z=4$ by [projected_dimension](../RescaledCenter.lean#L38). The operators $T_h$ stay in the original normalization.

For $\xi\in\widetilde D$ define a matrix $F_\xi(x)$ by

$$
\widetilde\gamma(F_\xi(x))=\widetilde m(x)\xi
\qquad (x\in U).
$$

It exists by the conductor condition and is unique by injectivity. The [pencil](../Pencil.lean#L18) is the linear family $B_\xi:U\to G$ given by

$$
B_\xi(x,y)=B_\xi(x)(y)=yF_\xi(x)=xF_\xi(y).
$$

The last equality is [reciprocity in the chart](../Pencil.lean#L38). In fact for **every** row $a\in V$, $x\mapsto aF_\xi(x)$ lies in $G$. This follows from $F_\xi(x)T_hy=F_\xi(y)T_hx$ by [chart_balances](../ChartSignal40.lean#L31) and [AllRows.first_sym](../FirstRows40.lean#L58). In particular $B_\xi(x)\in G$.

Here are the remaining properties of this family, collected as [Signal](../Signal40.lean#L16) in [specialize](../ChartSignal40.lean#L43).

* The [projected budget](../ExtraProduct40.lean#L52) gives $\dim\widetilde D+4\ge6$. Also $\xi\mapsto B_\xi$ is injective. We use [pencil_faithful](../PencilFaithful40.lean#L61), proved for a ready chart of length $39$ over an infinite field with the rectangular bound $33$ and $\dim\widetilde Z\le4$.
* Suppose $P,W\subseteq U$ are subspaces with $\dim P+\dim W\ge4$ and $B_\xi(P,W)=0$ for all $\xi$. Then the values $F(x)$ for $F\in G$, $x\in P$ span at least two dimensions.

For the second assertion, if all these values lie in a space of dimension at most one, choose a column $t$ such that evaluation at $t$ is injective there. The maps $x\mapsto F_\xi(x)t$ send $P$ into the annihilator of $W$ in the column space, of dimension $4-\dim W\le\dim P$. Since $\dim W\le3$, we have $\dim P\ge1$. The singular member argument yields nonzero $\xi$ and $0\ne x\in P$ with $F_\xi(x)t=0$. Every row of $F_\xi(x)$ lies in the tested space, so the matrix vanishes. But $\widetilde m(x)\ne0$ by [word_injective](../Projected.lean#L34), and [projected_nozero](../ProjectedNoZero40.lean#L37) excludes a zero product of nonzero elements of $\widetilde M$ and $\widetilde D$ on a ready chart of length at most $39$ with the rectangular bound. This proves [signal_cost](../SignalCost40.lean#L53).

## Filling the three dimensions

First, the $B_\xi$ have no common nonzero kernel vector $r$. Otherwise all images would lie in $G_0=\{F\in G:F(r)=0\}$ by symmetry. Their span has dimension at least two. Indeed, if every $B_\xi(x)$ were a multiple of one nonzero $F$, evaluation $\xi\mapsto B_\xi(u)$ at any $u$ with $F(u)\ne0$ would be injective. If $B_\xi(u)=0$ then $B_\xi(x)(u)=0$ for all $x$, forcing $B_\xi=0$. Such an injection into a line is impossible. Hence $\dim G_0\ge2$, and the values of $G$ at $r$ span at most a line. This violates the second signal property with $P=Kr$, $W=U$. See [Signal.no_common](../Signal40.lean#L32).

Suppose now every $B_\xi:U\to G$ has rank at most two. Choose one of maximal rank, call it $A$, and $0\ne r\in\ker A$. Choose another member $B$ with $B(r)\ne0$. Maximality gives $B(r)\in\operatorname{im} A$, hence $B(r,r)=0$. A symmetric member with $B(r)\ne0$ and $B(r,r)=0$ has rank at least two. Otherwise every $B(x)$ would be a multiple of $B(r)$ and $B(r,x)=B(x,r)$ would vanish identically. Thus both ranks are two.

Take $0\ne s\in\ker B$. Then $r,s$ are independent and $A(s)\ne0$. By maximality again, $A(s)\in\operatorname{im}B$. The image planes are distinct since every element of $\operatorname{im}A$ kills $r$ while some element of $\operatorname{im}B$ does not. They span $G$ and meet in a line containing both $B(r)$ and $A(s)$. Write $A(s)=tB(r)$. These are [Signal.joint](../JointSignal40.lean#L49) and [Signal.common_line](../CommonSignal40.lean#L21).

For any maximal member with kernel vector $v$, the same maximality argument gives $B_\xi(v,v)=0$ for all $\xi$. This applies to $r,s$ and also to $r+s$. Indeed $A-tB$ kills $r+s$ and has rank two since its value at $s$ is nonzero but vanishes on $s$. Polarization gives $B_\xi(P,P)=0$ for $P=Kr+Ks$. Yet every element of $G=\operatorname{im}A+\operatorname{im}B$ takes $P$ into the image of the single map $B(r):U\to V^*$, by symmetry and $A(s)=tB(r)$. That map kills $P$ and has rank one. This contradicts the signal property with $W=P$.

Consequently [Signal.invertible](../SignalIso40.lean#L21) gives a member $X:U\to G$ which is injective, hence an isomorphism. In particular $\dim G=3$. Write $X(x,y)=X(x)(y)$. We will use both identities

$$
X(x,y)=X(y,x),\qquad
X(u,x)(T_hy)=X(u,y)(T_hx).
\tag{1}
$$

There is a nonzero $r$ with $\operatorname{rank} X(r)=1$. Indeed choose a member $B$ independent of $X$, using faithfulness and $\dim\widetilde D\ge2$. Then $L=X^{-1}B$ is nonscalar and $X(Lx,y)=X(x,Ly)$. Subtract an eigenvalue times the identity to get a nonzero singular $R$ with the same symmetry. If $\operatorname{rank}R=1$, take $r=Rx\ne0$, so $X(r)=X(x)\circ R$. If $\operatorname{rank}R=2$, take $0\ne r\in\ker R$, so $X(r)$ kills $\operatorname{im}R$. In each case injectivity of $X$ gives rank exactly one. This is [Signal.rank_one](../SimpleSignal40.lean#L48).

## Spanning and evaluation at a rank-one member

We need the [Covers](../ChartNoRow40.lean#L16) property $\sum_h T_h(V)=V$. Here is the argument of [Narrow.covers](../NarrowThree40.lean#L35) under our hypotheses. Suppose $0\ne b\in V^*$ kills all these images. For every typical $f\in S$, $G$ contains $\operatorname{Hom}(U,Kb)$, so equality follows from $\dim G\le3$. In particular every row of every $F_\xi(x)$ belongs to $Kb$. Taking $\xi\ne0$ and undoing the rescaling gives $w=c^{-2}\xi\ne0$ with

$$
m(x)w\in L_b=\{\gamma(vb):v\in V\}\qquad(x\in\ker f).
\tag{2}
$$

Here $vb$ is an outer product. See [fixed_word](../FixedGeneric40.lean#L46).

In fact a nonzero $w$ satisfying (2) exists for each $f\in S$. If it failed at one $f_0$, choose $u$ with $f_0(u)=1$. Near $f_0$ impose $f(u)\ne0$ and test (2) on $x=f(u)v-f(v)u$ for a fixed basis of vectors $v$ of $V$. These $x$ span $\ker f$, and the test modulo $L_b$ is linear in $w$ with coefficients linear in $f$. A maximal minor witnessing injectivity at $f_0$ stays nonzero on a set open along lines meeting $S$. This would give failure at a typical center too. We now use the technical theorem [Fixed.no_fixed_at](../FixedLineWide40.lean#L1292). Given the length-$39$ data with $z=4$, the rectangular bound $33$ and a fixed $b\ne0$, there is no nonempty set of nonzero normals open along lines on which (2) admits a nonzero $w$ for every normal. Applying it to $S$ proves the claim, as in [Physical.no_common](../NoCommonThree40.lean#L62).

In fact $\sum_h T_h(U)=V$. Otherwise some nonzero $b$ satisfies $bT_h=\lambda(h)f$ for every $h$, with $\lambda\in H^*$ nonzero by Covers. Differentiate this global identity and evaluate at $x\in U$. The terms $bT_{h'}x$ and $(\lambda(h))'f(x)$ vanish, and the terms involving $x'$ cancel by the same identity. For each $q=f'$ we obtain

$$
b'T_hx=\lambda(h)q(x)\qquad(x\in U).
$$

For $\lambda(j)\ne0$ this makes $T_j|_U$ injective, hence onto $\ker b$. If $h\in\ker\lambda$ and $x\in U$, write $T_hx=T_jv$ with $v\in U$. Then $\lambda(j)q(v)=0$ for every $q$, so $T_hx=0$. This contradicts $\dim E_x\ge2$ at any $x\ne0$ in $U$, proving [no_row](../ChartNoRow40.lean#L30).

It follows that symmetrizers with image in any one line $Kb$ form a space of dimension at most one. Choose $h,x$ with $b(T_hx)\ne0$. A symmetrizer $v\mapsto a(v)b$ must satisfy $a(v)b(T_hx)=a(x)b(T_hv)$ and is determined by $a(x)$.

Now take **any** $r$ with $\operatorname{rank} X(r)=1$. By (1), $F\mapsto F(r)$ on $G$ has image $\operatorname{im}X(r)$ and a two-dimensional kernel $G_r$. For $F\in G_r$,

$$
F(x)(T_hr)=F(r)(T_hx)=0.
$$

Thus all its values lie in $E_r^\perp$. This annihilator has dimension at least two by the preceding line bound. Since $\dim E_r\ge2$, both dimensions equal two. These are [spanAlong](../SimpleAxis40.lean#L29) and [axis_price](../SimpleAxis40.lean#L52).

## The diagonal alternative

Suppose every rank-one $X(r)$ satisfies $X(r,r)\ne0$. Choose one such $r$. Then $U=Kr\oplus P$ with $P=\ker X(r)$ a plane. For $x\in P$, $X(x)\in G_r$, so $X(P,P)\subseteq E_r^\perp$. This gives a family of maps between planes parameterized by $P$. Choose nonzero $p,q\in P$ with $X(p,q)=0$ by the singular member argument. Since $X(p)$ kills $r,q$ and $X(q)$ kills $r,p$, both have rank one. Thus $X(p,p)$ and $X(q,q)$ are nonzero, forcing $p,q$ independent. We have a basis $(v_1,v_2,v_3)=(r,p,q)$ of $U$ in which all mixed terms vanish, as in [Triple.diagonal](../AxisBinary40.lean#L59).

Let $l_j$ be the dual coordinates, extended to $V$, and put $b_j=X(v_j,v_j)$ and $\alpha_j(h)=b_j(T_hv_j)$. By (1),

$$
b_j(T_hx)=\alpha_j(h)l_j(x)\qquad(x\in U).
\tag{3}
$$

Each $\alpha_j$ is nonzero because the restricted images span $V$. Applying the three $b_j$ to $T_hv_k$ gives $\alpha_k(h)$ times the $k$th coordinate vector. Hence $L=\bigcap_j\ker b_j$ is a line. If all $\alpha_j(h)$ vanish, then $T_h(U)\subseteq L$, forcing $h=0$ by the section rank bound. Thus the $\alpha_j$ are coordinates on $H$, with dual basis $h_1,h_2,h_3$. This is [Triple.coordinates](../AxisCoordinates40.lean#L88).

### Why the diagonal identities cannot persist

Write $A_{jk}=T_{h_j}v_k$. All off-diagonal $A_{jk}$ lie in $L$. Fix distinct $i,j,k$. Equation (3) implies $b_iT_{h_j}=\mu_{ij}f$ on $V$. We show $\mu_{ij}=0$.

Suppose otherwise and prescribe $f'=l_k$. Then $f(v_s')=-l_k(v_s)$, in particular $v_i',v_j'\in U$. Put $w=b_i'$. Differentiate $b_i(A_{jk})=0$. The term $b_i(T_{h_j'}v_k)$ vanishes by (3), while $b_i(T_{h_j}v_k')=-\mu_{ij}$. Interchanging $j,k$ in this calculation with the **same** derivative gives

$$
w(A_{jk})=\mu_{ij}\ne0,\qquad w(A_{kj})=0.
$$

Thus $w$ is injective on $L$ and $A_{kj}=0$. This choice is [Triplet.choose_derivative](../DiagonalEnd40.lean#L184).

Differentiating the vector identity $A_{kj}=0$ gives

$$
T_{h_k'}v_j+T_{h_k}v_j'=0.
$$

Applying $b_j,b_k$ yields $\alpha_j(h_k')=0$ and $l_k(v_j')=0$. Expanding in the two bases and using $A_{kj}=0$ leaves

$$
\alpha_i(h_k')A_{ij}+l_i(v_j')A_{ki}=0.
$$

Differentiating $b_i(A_{ki})=b_i(A_{ij})=0$ gives $\alpha_i(h_k')=-w(A_{ki})$ and $l_i(v_j')=-w(A_{ij})$, respectively. Applying $w$ to the last vector equation therefore gives

$$
2w(A_{ki})w(A_{ij})=0.
$$

But $A_{ki}\ne0$ since otherwise $T_{h_k}|_U$ would have rank at most one. Also $A_{ij}\ne0$ since otherwise $\dim E_{v_j}\le1$. Both vectors belong to $L$, a contradiction in characteristic zero. This proves [Triplet.entry_vanish](../DiagonalEnd40.lean#L250) by the argument of [zero_tangent](../DiagonalEnd40.lean#L205).

All off-diagonal functionals $b_iT_{h_j}$ now vanish on $V$. The three diagonal functionals $b_iT_{h_i}$ have a common nonzero kernel vector $x$ in dimension four. Then $E_x\subseteq L$, again impossible. This is [Physical.no_diagonal](../DiagonalEnd40.lean#L296).

## Construction of the pole

Hence there is $0\ne y\in U$ with $\operatorname{rank}X(y)=1$ and $X(y,y)=0$. Set $E=E_y$, $Y=E^\perp$ and complete $y$ to a basis $y,p,q$ of $U$. The map $G_y\to Y\oplus Y$ taking $F$ to $(F(p),F(q))$ is injective. Its image has dimension two in dimension four. For every $h$, the functional

$$
(a,d)\longmapsto a(T_hq)-d(T_hp)
$$

annihilates this image. The map from $H$ into the two-dimensional annihilator thus has a nonzero kernel vector $i$. Testing separately on the two summands gives $T_ip,T_iq\in E$, and $T_iy\in E$ by definition. This proves $T_i(U)\subseteq E$ by [Axis.plane](../AxisSkew40.lean#L61). Equality follows from the section rank bound.

Choose $t\in U$ with $b=X(y,t)\ne0$. Write $X(y,x)=l(x)b$ on $U$ and extend $l$ to $V$. Then $l(t)=1$ and $l(y)=0$. Put $\alpha(h)=b(T_ht)$. By (1),

$$
b(T_hx)=l(x)\alpha(h)\quad(x\in U),\qquad
X(t,t)(T_hy)=X(t,y)(T_ht)=\alpha(h).
$$

Since the restricted images span $V$, $\alpha\ne0$. To check the last compatibility condition, choose $g$ with $T_gy=T_it$. If $v\in U$, $l(v)=0$ and $T_hy=T_iv$, then (1) gives

$$
\begin{aligned}
\alpha(h)&=X(t,t)(T_iv)=X(t,v)(T_it)\\
&=X(v,t)(T_gy)=X(v,y)(T_gt)=0.
\end{aligned}
$$

This completes [Triple.pole](../AxisPole40.lean#L18). We record the conclusion in full.

**Pole lemma** ([Narrow.axes](../AxisPlane40.lean#L15)). Under the hypotheses above, for each finite $C\subset K$ there is a typical $f\ne0$ free over $C$ and there are $y\in V$, $b,l\in V^*$, $\alpha\in H^*$ and $i\in H$ satisfying the following [Pole](../Pole40.lean#L13) conditions.

* With $U=\ker f$, we have $0\ne y\in U$, $b\ne0$, $\alpha\ne0$, $l(y)=0$ and $l|_U\ne0$.
* For all $h\in H$ and $v\in U$, $b(T_hv)=\alpha(h)l(v)$.
* The parameter $i$ is nonzero, $E=\{T_hy:h\in H\}$ has dimension two, and $T_i(U)\subseteq E$.
* There exists $c\in V^*$ with $c(T_hy)=\alpha(h)$ for all $h\in H$.
* For every $v\in U\cap\ker l$ and every $h\in H$, $T_hy=T_iv$ implies $\alpha(h)=0$.

In particular $T_i(U\cap\ker l)$ lies in the line $\{T_hy:h\in\ker\alpha\}=E\cap\ker c$. Indeed $c|_E\ne0$, so $E\cap\ker c$ has dimension one.

---

Continue to [Chapter 8. Extending the row identity](stability.md).
