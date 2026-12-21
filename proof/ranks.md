# The last two ranks

[Contents](README.md) · [Previous chapter](stability.md) · [Next chapter](small.md) · [PDF](rank40.pdf)

We retain the notation of the [stationarity argument](stability.md). In particular

$$
 \begin{gathered}
 U=\ker f,\quad A=T_i,\quad E=A(U)=\{T_hy:h\in H\},\\
 P=\ker\alpha,\quad Q=U\cap\ker p,\quad L=E\cap\ker c=A(Q),\\
 bT_h=\alpha(h)p,\quad c(T_hy)=\alpha(h),\quad i\in P,\quad 0\ne y\in Q .
 \end{gathered}
$$

The spaces $P,Q,E$ have dimension two and $L$ has dimension one. Every allowed derivation preserves $P$ in the sense that $h\in P$ implies $h'\in P$. It also has $p'\in Kp$. We may choose the derivative of $f$ arbitrarily. Every operator $T_h$ with $h\ne0$ has rank at least two even on $U$.

Since $A(U)$ is a plane and $U$ is a hyperplane, the only possible ranks of $A$ are two and three. We exclude each. This will finish the case $z=4$.

## Rank three

Assume $\operatorname{rank} A=3$. Then $A^{-1}(E)$ has dimension three and contains $U$, so it equals $U$. Let $0\ne z_0$ span $\ker A$. The line $\ker(A|_U)$ is contained in $Q$ by the pole calculation, hence $z_0\in Q$.

**A first direction of motion.** Choose a derivation with $f'(z_0)\ne0$. Differentiating $f(z_0)=0$ and $Az_0=0$ gives

$$
 f(z_0')=-f'(z_0)\ne0,\qquad T_{i'}z_0=-Az_0'\notin E .
$$

The last step uses $A^{-1}(E)=U$. Since $i'\in P$, the subspace of $h\in P$ with $T_hz_0\in E$ is proper. It contains $i$ and hence is precisely $Ki$. Also $z_0$ cannot be proportional to $y$, because every $T_hy$ belongs to $E$. Thus $Q=\langle z_0,y\rangle$ and $Ay\ne0$.

The map $H\to E$ evaluating at $y$ has one-dimensional kernel. Choose $j\ne0$ in that kernel. Then $\alpha(j)=c(T_jy)=0$, while $Ay\ne0$ shows $j\notin Ki$. It follows that $T_jz_0\notin E$. This is the separation used in [Steep40](../Steep40.lean#L79).

**A second direction of motion.** From now on primes denote a new derivation with $f'=p$. For any $x\in Q$ we have $f(x')=-p(x)=0$. We also have $p(x')=-p'(x)=0$, because $p'$ is proportional to $p$. Thus $x'\in Q$ for this derivation.

Differentiating $Az_0=0$ again gives $T_{i'}z_0=-Az_0'\in E$. We just proved that this implies $i'\in Ki$, since $i'\in P$. Also

$$
 T_j y'=-T_{j'}y\in E.
$$

As $y'\in Q$, $T_jy=0$ and $T_jz_0\notin E$, we must have $y'\in Ky$.

Now choose $v\in U$ with $p(v)\ne0$, and write $Av=T_h y$ for some $h$. Its derivative gives

$$
 Av'=T_{h'}y+T_hy'-T_{i'}v\in E.
$$

It follows that $v'\in U$. But $f(v')=-p(v)\ne0$, the required contradiction. See [steep_absurd](../Steep40.lean#L173). The two choices of derivation play different roles. The first identifies a line in the fixed plane $P$. The second forces the new $i'$ to lie on that line.

## Rank two and motion of the kernel

Assume now that $\operatorname{rank}A=2$. Then $\operatorname{im}A=E$ and $K_0=\ker A$ is a plane. We first prove that

$$
 i'\in Ki\quad\text{for every allowed derivation}.
$$

Fix a derivation and set $B=T_{i'}$, $C=T_{i''}$ and $D=T_{i'''}$ in this section. Suppose $i'$ is independent of $i$. At any nonzero argument $x$, the kernel of $h\mapsto T_hx$ has dimension at most one. Hence $A$ and $B$ have no common nonzero kernel vector. In particular $B|_{K_0}$ is injective.

For every $k\in K_0$, differentiate $Ak=0$ once, twice and three times. The [three identities](../FlatMoves40.lean#L32) are

$$
 \begin{aligned}
 Bk+Ak'&=0,\\
 Ck+2Bk'+Ak''&=0,\\
 Dk+3Ck'+3Bk''+Ak'''&=0 .
 \end{aligned}
$$

The first implies $B(K_0)\subseteq E$, hence equality by injectivity. For each $x\in V$, take $k\in K_0$ with $Bk=-Ax$. Then $k'-x\in K_0$. This lets us work with an arbitrary class modulo $K_0$ without assuming that differentiation is $K$-linear.

**A shortcut using stationarity.** Here $i,i',i''$ all lie in the plane $P$, since each differentiation preserves $P$. Thus the assumed independence of $i,i'$ forces $C$ to be a combination of $A,B$. In particular $C(K_0)\subseteq E$. The second equation then puts $Bk'\in E$ for every $k\in K_0$. By lifting, $B(V)\subseteq E$. This contradicts the second plane exclusion. The first two derivatives already suffice under the full hypotheses of this chapter.

**The stronger intermediate estimate in Lean.** The formal proof establishes $B(V)\subseteq E$ even before using the stability of $P$. To see the extra argument, set the shortcut aside. Put $F=E+C(K_0)$. By the second equation, $Bk'\in F$ for all $k\in K_0$. As $B(K_0)\subseteq E$, the lifting property just proved yields $B(V)\subseteq F$. To prove the stronger estimate, suppose $B(V)\not\subseteq E$. Then $C$ is independent of $A,B$, since otherwise $F=E$.

The three operators now span the whole system. In particular $Dk\in F$ for $k\in K_0$. The third equation shows $Ck'\in F$, and lifting once more gives $C(V)\subseteq F$. Since the images of the system together span $V$, we have $F=V$. Thus the map $K_0\to V/E$ induced by $C$ is an isomorphism.

Apply the lifting property to $x=y$. We get $k'-y\in K_0$, so $Bk'\in E$ because $By\in E$. The second equation gives $Ck\in E$, whence $k=0$ by the isomorphism. Thus $y\in K_0$. But $Cy\in E$ as well, now giving $y=0$. This contradicts the pole lemma.

This proves the assertion on $i'$. The calculation using three derivatives is [flat_moves](../FlatMoves40.lean#L209). Here we used [no_shared](../NoSharedPlane40.lean#L134) to pass from inclusion of images to proportionality, since the span of two independent parameters in $H$ is the kernel of a nonzero functional. The Lean proof also establishes [flat_proportional](../FlatProportional40.lean#L320) in a setting where the chart exclusion need not be supplied.

## A forbidden one-dimensional evaluation

We are still in rank two. Since $i'\in Ki$, differentiation preserves $K_0$ and $E$. Indeed, for $Ax=0$ one has $Ax'=-T_{i'}x=0$. For $w=Ax$, the equality $w'=T_{i'}x+Ax'$ puts $w'$ in $E$. This holds for every allowed derivation.

We first extend the identity $A(Q)=L$ to

$$
 A(\ker p)=L.
$$

Choose $0\ne k\in\ker(A|_U)\subseteq Q$ and prescribe $f'(k)\ne0$. Then $k'\in K_0$ and $p(k')=0$ by stability, but $k'\notin U$. Thus $k,k'$ span $K_0$ and $K_0\subseteq\ker p$. The three-space $\ker p$ has a one-dimensional image under $A$, necessarily $L$ since it contains $A(Q)$. See [kernel_witness](../PoleFlat40.lean#L113) and [broad_null](../PoleFlat40.lean#L143).

Take a derivation with $f'(y)\ne0$ and put $w=y'$. Then $w\notin U$ and $w\in\ker p$. Also $T_hw\in E$ for every $h$, since $T_hy\in E$, $E$ is preserved under differentiation and $T_{h'}y\in E$. It follows that $T_h$ sends the entire plane $Y=\langle y,w\rangle$ into $E$.

We claim $Ay\ne0$. Otherwise $y,w\in K_0$ by stability and $Y=K_0$. Take parameters $j,k$ complementary to $Ki$ in $H$. Some nonzero combination of the two maps $T_j,T_k:Y\to E$ has a nonzero kernel vector $v$, by the determinant of a two-by-two pencil over the algebraically closed field. This would put two independent parameters in the kernel of evaluation at $v$ because $Av=0$ too. The evaluation bound forbids this, proving the claim.

As $Ay\in L$, we now have $L=K Ay$. For $h\in P$, choose $a$ with $T_hy=aAy$. The parameter $j=h-ai$ belongs to $P$ and kills $y$. Differentiating this identity gives

$$
 T_jw=-T_{j'}y\in L
$$

because $j'\in P$. Since $Aw\in L$ we have $T_hw\in L$ for all $h\in P$. Consequently the form $h\mapsto c(T_hw)$ vanishes on $P=\ker\alpha$. It is some scalar multiple $s\alpha$. Recalling $c(T_hy)=\alpha(h)$, we conclude

$$
 T_h(w-sy)\in E\cap\ker c=L \qquad(h\in H).
$$

This is impossible. The argument $w-sy$ is nonzero because $w\notin U$, yet all its evaluations lie on a line. This last step is [low_eval](../PoleFlat40.lean#L269), used in [flat_absurd](../PoleFlat40.lean#L334).

## What we have gained

Ranks two and three were the only possibilities. We have therefore ruled out the three-dimensional operator system under the hypotheses of [Narrow.absurd](../RankForty.lean#L20). Combining the preceding chapters gives the following statement, with the quantifiers needed for the smaller dimensions.

For every nonzero-term length-39 formula, the column preparation and the mixed contraction condition hold simultaneously on some nonempty line-open set. For each column there, the prepared window has $z\le4$. At $z=4$ we would have $z_*=4$ and $t_*=3$. The rank-one exclusion would allow us to obtain a pole, contradicting what we have just proved. Thus $z\le3$ on each of these windows and $z_*\le3$ for the original formula on that set of columns. Because the statement applies to **every** starting formula, it applies to a cyclic rotation as well. This is the input to the [small-dimension argument](small.md).

---

Continue to [Chapter 10. The small second conductors](small.md).
