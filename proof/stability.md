# Extending and differentiating the row identity

[Contents](README.md) · [Previous chapter](pole.md) · [Next chapter](ranks.md) · [PDF](rank40.pdf)

The pole lemma gives the identity $b(T_hv)=\alpha(h)l(v)$ **on** a hyperplane $U$. It does not yet say that it holds outside $U$. Nor does it say that $b,\alpha,l$ stay fixed as the hyperplane varies. Both issues matter when we differentiate the equation of a kernel.

We work in the setting of the [pole lemma](../Pole40.lean#L13). Keep $E_x=\{T_hx:h\in H\}$, with $\dim E_x\ge2$ for $x\ne0$, and put

$$
 A=T_i,\qquad E=E_y=A(U),\qquad
 P=\ker\alpha\subseteq H,\qquad Q=U\cap\ker l .
$$

Here $V$ has dimension four, $H$ and $U=\ker f$ have dimension three, and $P,Q,E$ are planes in their respective spaces. In this chapter $\alpha$ denotes the local form on $H$. Let $c$ be the covector with $c(T_h y)=\alpha(h)$ from the pole lemma. Then

$$
 L=\{T_hy:h\in P\}=E\cap\ker c
$$

is a line, since $c$ is nonzero on $E$.

## Two planes that cannot occur

We first prove two exclusions. The dimensions in each are important. The first concerns a hyperplane in the argument space $V$ and the second a plane in the parameter space $H$.

**First exclusion.** There is no three-space $M\subset V$ and fixed plane $W\subset V$ with $T_h(M)\subseteq W$ for every $h$.

Indeed, for every nonzero $x\in M$, the evaluation bound forces $E_x=W$. For every $0\ne\lambda\in W^*$ the map

$$
 M\longrightarrow H^*,\qquad x\longmapsto\big(h\mapsto\lambda(T_hx)\big)
$$

is therefore injective. It is a map between three-spaces, so it is invertible. Its determinant would be a homogeneous cubic in two coordinates of $\lambda$ that does not vanish at any nonzero point. This is impossible over an algebraically closed field. See [no_fixed_plane](../NoFixedPlane40.lean#L13).

**Second exclusion.** There is no plane $P_0\subset H$ and fixed plane $W\subset V$ with $T_h(V)\subseteq W$ for all $h\in P_0$.

To prove this, use the generic hyperplane and the symmetrizers from the preceding chapter. The facts we need are

* $\operatorname{rank}(T_h|_U)\ge2$ for nonzero $h$, and the sum of all $T_h(U)$ is $V$,
* for $F\in G$ one has $F(u)(T_hv)=F(v)(T_hu)$ for all $u,v\in U$,
* $G$ has no common nonzero kernel vector. Indeed there is an isomorphism $X:U\to G$ with $X(u)(v)=X(v)(u)$. If all $F$ vanish on $v$ then $X(v)=0$.

Suppose $P_0,W$ exist. For each $0\ne h\in P_0$ the restriction $T_h|_U$ maps onto $W$, so its kernel is a line. Two independent parameters in $P_0$ have distinct kernel lines. Otherwise two independent parameters vanish at a common nonzero argument $v$, giving $\dim E_v\le1$.

For a fixed $F\in G$, consider $u\mapsto F(u)|_W$. By symmetry it kills every one of those kernel lines. It therefore has rank at most one. If it has rank one, write $F(u)|_W=q(u)\lambda$ with $q\ne0$ and $\lambda\ne0$. Symmetry gives

$$
 q(u)\lambda(T_hv)=q(v)\lambda(T_hu) \qquad(h\in P_0).
$$

Choose $u$ with $q(u)=1$. Some $0\ne h\in P_0$ has $\lambda(T_hu)=0$, forcing $\lambda$ to vanish on $T_h(U)=W$. This is a contradiction. Consequently every $F(u)$ annihilates $W$.

Take $j$ complementary to $P_0$. The map $U\to V/W$ induced by $T_j$ has a nonzero kernel vector $v$. Then $T_hv\in W$ for every $h$. Symmetry gives $F(v)(T_hu)=0$ for every $F,h,u$. The restricted images span $V$, so $F(v)=0$ for all $F$. This violates the third fact. This argument is formalized in [NoSharedPlane40](../NoSharedPlane40.lean#L13).

## From an identity on the section to an identity everywhere

Since $l(y)=0$, $b$ annihilates $E$. As $A(U)=E$ and $l|_U\ne0$, the row identity implies $\alpha(i)=0$. Also $A(Q)\subseteq L$ by the last condition of the pole lemma. It cannot be zero, because $Q$ has codimension one in $U$ and $A(U)$ has dimension two. We have proved

$$
 i\in P,\qquad A(Q)=L,\qquad \ker(A|_U)\subseteq Q .
$$

The last inclusion follows from rank-nullity on $Q$ and $U$, since both kernels are lines.

Choose $r$ with $f(r)=1$. For $h\in P$, the form $bT_h$ vanishes on $U$. Thus

$$
 b(T_hv)=\mu_h f(v)\quad(v\in V),\qquad \mu_h=b(T_hr).
$$

We will prove all $\mu_h$ vanish. Let $g$ be an arbitrary covector and choose a derivation killing the fixed matrix coefficients of $T$ with $f'=g$. For $v\in Q$ and $h\in P$, differentiate the equality $b(T_hv)=\alpha(h)l(v)$. The derivative of the right side vanishes since both factors vanish at these arguments. On the left $b(T_{h'}v)=0$ because $l(v)=0$, and $b(T_hv')=\mu_h f(v')=-\mu_h g(v)$. Therefore

$$
 b'(T_hv)=\mu_h g(v)\qquad(h\in P,\ v\in Q).
$$

This is [Pole.differentiate](../PoleLeft40.lean#L22). We have used no stability of $P$ or $Q$.

Take $0\ne z\in\ker(A|_U)$ and first choose $g(z)=1$. Setting $h=i$ and $v=z$ proves $\mu_i=0$. Next choose a new derivation with $g(y)=1$. For any $h\in P$, $T_hy\in L=A(Q)$, so choose $v\in Q$ with $T_hy=Av$. Using the **same** derivation for these two representations gives

$$
 \mu_h=b'(T_hy)=b'(Av)=\mu_i g(v)=0.
$$

It follows that $bT_h=0$ on all of $V$ for every $h\in P$. Choose $j$ with $\alpha(j)=1$ and define $p=bT_j$. Since $h-\alpha(h)j\in P$ we obtain

$$
 b(T_hv)=\alpha(h)p(v)\quad(h\in H,\ v\in V),
 \qquad p|_U=l|_U.
$$

In particular $p\ne0$ and $Q=U\cap\ker p$. See [Pole.left_fixed](../PoleLeft40.lean#L118) and [Pole.total](../Stationary40.lean#L155).

## Why the line of $b$ is fixed

Fix any derivation killing the matrix coefficients of $T$. In a fixed basis of $H$ write $\alpha'$ for differentiation of the coordinates of the functional. Thus $(\alpha(h))'=\alpha'(h)+\alpha(h')$. Differentiating the global identity at fixed basis vectors of both spaces, then extending linearly, gives

$$
 \begin{aligned}
 b'(T_hv)&=\alpha'(h)p(v)+\alpha(h)p'(v),\\
 b''(T_hv)&=\alpha''(h)p(v)+2\alpha'(h)p'(v)+\alpha(h)p''(v).
 \end{aligned}
$$

Equivalently one can differentiate with moving vectors and cancel the terms from $h'$ and $v'$ by the global identity. The first computation is [row_diff](../Stationary40.lean#L67). The formal version [row_diff2](../Stationary40.lean#L74) specializes the second to $v\in\ker p$, which is all we will use.

Suppose $b,b'$ are independent. Then $W=\ker b\cap\ker b'$ is a plane. The three covectors $p,p',p''$ have a common nonzero kernel vector $x$ in dimension four. Both displayed equations and the original identity show that $E_x$ is killed by $b,b',b''$. Since $\dim E_x\ge2$, we have $E_x=W$ and therefore

$$
 b''|_W=0.
$$

For $h\in P$ and $w\in\ker p$ the first derivative and the original identity show $T_hw\in W$. The second derivative now reads

$$
 0=2\alpha'(h)p'(w).
$$

It holds for **every** such $h,w$. Since the characteristic is zero, either $\alpha'$ vanishes on $P$ or $p'$ vanishes on $\ker p$.

* In the first case $T_h(V)\subseteq W$ for all $h\in P$, by the first derivative and the original identity. This violates the second exclusion.
* In the second case $T_h(\ker p)\subseteq W$ for all $h\in H$. This violates the first exclusion.

We conclude that $b'$ is a scalar multiple of $b$ for every allowed derivation. This is [Physical.fixed_row](../Stationary40.lean#L119). Returning to the first derivative with $h\in P$ and $p(v)\ne0$ gives $\alpha'(h)=0$. Likewise $p'(v)=0$ on $\ker p$ by taking $\alpha(h)\ne0$. As both forms are nonzero, each derivative is proportional to the corresponding form.

## What can now be differentiated

For every derivation killing the matrix coefficients of $T$ we have proved

$$
 h\in P\ \Longrightarrow\ h'\in P,\qquad
 p'\in Kp .
$$

The first implication follows by differentiating $\alpha(h)=0$ and using $\alpha'(h)=0$. In particular the derivative of $i$ belongs to $P$. This is the [stationarity lemma](../Stationary40.lean#L175). The covector $f$ itself is still free to move. We will use this difference to force a contradiction at each possible rank of $A$.

---

Continue to [Chapter 9. The last two ranks](ranks.md).
