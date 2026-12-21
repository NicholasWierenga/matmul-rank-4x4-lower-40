# From a short formula to two conductors

[Contents](README.md) · [Next chapter](choices.md) · [PDF](rank40.pdf)

A product can contribute to many output entries. A useful way to count products is therefore to look for linear combinations of the inputs that make entire groups of terms disappear. The same list of terms must work for every such specialization, and every specialization inherits identities from the tensor. We will keep these identities in a coordinate space with one coordinate per product.

## The claim and the order of multiplication

**Theorem.** If $r$ products of complex linear forms, one form in the first matrix and one in the second, suffice to express every entry of the product of two $4\times4$ matrices by linear recombination, then $r\ge 40$.

The equivalent tensor statement quantifies over three arrays $U_i,V_i,W_i$ of matrices, indexed by $i\in I$, where $|I|=r$. It assumes the identities

$$
\sum_{i\in I}(U_i)_{ab}(V_i)_{b'c}(W_i)_{c'a'}
=\delta_{bb'}\delta_{cc'}\delta_{aa'}
$$

for all six indices in $\{1,2,3,4\}$. These are the coefficients of the monomials of the trilinear form, so testing them all is equivalent to testing the polynomial identity. The bound concerns exact equalities. An approximation by tensors of lower rank need not provide such arrays.

To work with traces, put

$$
\alpha_i(A)=\operatorname{tr}(U_iA),\quad
\beta_i(B)=\operatorname{tr}(V_iB),\quad
\gamma_i(C)=\operatorname{tr}(W_iC).
$$

For instance the first form sums $(U_i)_{ab}A_{ba}$. Contract the coefficient identities with $A_{ba}B_{cb'}$ and sum over $a,b,b',c$. The resulting entry at $(c',a')$ is $\sum_b B_{c'b}A_{ba'}$. Thus the convention in the proof is

$$
 BA=\sum_{i\in I}\alpha_i(A)\beta_i(B)W_i,\qquad
 \operatorname{tr}(CBA)=\sum_{i\in I}\alpha_i(A)\beta_i(B)\gamma_i(C).
$$

This accounts for the order of the two factors. It amounts to transposing the ordinary inputs and output. The coefficient conversion is proved in [RankBridge40](../RankBridge40.lean#L26). The [unfolded statement](../Rank40Solution.lean) and the [application to the repository's definition](../AsStated.lean) have the same type up to definitional equality.

## Why exactly 39 nonzero terms suffice for a contradiction

Suppose $r\le39$. Remove all terms with a zero factor. At least one nonzero term remains. Split any nonzero term into two nonzero terms by replacing its first form with two copies of half that form. Iterating gives exactly 39 nonzero terms. Repetition is permitted throughout.

We need to vary some parameters algebraically while holding the original coefficients fixed. For uniformity, the formal proof works over an uncountable algebraically closed field $K$ of characteristic zero. A complex formula still works over any field containing $\mathbb C$, since its coefficient identities persist. [ScalarForty](../ScalarForty.lean#L13) takes an algebraic closure of a fraction field of a polynomial ring over $\mathbb C$ with variables indexed by subsets of $\mathbb N$. This provides the required field without needing a particular presentation of the complex numbers. Only the formula is extended. Any generic parameters used below are chosen in the new field.

The Lean reduction uses the more general [length and scalar extension lemma](https://github.com/AIV5/mmrank21/blob/d61cecdb1893b34b582bf9ad34ba0e39385328a5/MMRank/AlgebraicClosureReduction.lean#L44). In particular the proof does not assume that the original formula is minimal or that its terms are distinct.

## Three reconstruction identities

Write $V=K^4$, using row and column notation as appropriate. We use the bilinear pairing given by the sum of products of coordinates, with no complex conjugation. For matrices, the trace pairing $(X,Y)\mapsto\operatorname{tr}(XY)$ is nondegenerate since the matrix units test all entries.

The trace identity is cyclic. Varying one argument at a time gives

$$
 BA=\sum_i\alpha_i(A)\beta_i(B)W_i,\qquad
 CB=\sum_i\beta_i(B)\gamma_i(C)U_i,\qquad
 AC=\sum_i\gamma_i(C)\alpha_i(A)V_i.
$$

We call these the reconstruction identities. The maps $\alpha,\beta,\gamma$ into $K^I$ are injective. For instance $\alpha(A)=0$ gives $BA=0$ for all $B$, in particular $A=0$. The remaining two cases follow by cycling. All three images have dimension 16.

A vector in $K^I$ is called a *word*. Write $xy$ for entrywise multiplication and $XY$ for the **linear span** of all products $xy$ with $x\in X$ and $y\in Y$. Write $\langle x,y\rangle=\sum_i x_i y_i$. The conductor of $X$ into $L$ is

$$
 (L:X)=\{q\in K^I \mid Xq\subseteq L\}.
$$

For a simple example, if $X=\langle\mathbf1,x,y\rangle$, then $q\in(L:X)$ means exactly $q,xq,yq\in L$. A conductor is a linear space, and can be computed as the kernel of a system of linear maps into a quotient by $L$.

## A zero product in matrix space

Fix a nonzero column $\eta$. Restrict $A$ to the matrices $\eta u$, with $u$ a row, and $B$ to the matrices satisfying $B\eta=0$. Their product $BA$ is always zero. Define

$$
 m(u)=\alpha(\eta u),\qquad M_* = m(V),\qquad
 B_0=\{\beta(B)\mid B\eta=0\},\qquad N=\operatorname{im}\gamma .
$$

These spaces have dimensions $4,12,16$, respectively. In coordinates $m(u)_i=u U_i\eta$. The trace identity on this restriction gives

$$
 \langle mb,n\rangle=0
 \qquad(m\in M_*,\ b\in B_0,\ n\in N).
$$

Thus $M_* B_0\subseteq N^\perp$ has dimension at most 23, while $M_*N\subseteq B_0^\perp$ has dimension at most 27. Both products come from the same four-dimensional multiplier space.

**A useful injectivity property.** We choose $\eta$ so that, for every subset $G\subseteq I$, the dimension of the span of the $U_i\eta$ for $i\in G$ is as large as possible over all choices of $\eta$. This is possible by taking one nonzero maximal minor for each subset and avoiding their zero sets. The preparation in the next chapter includes this property.

If $m(u)\beta(B)=0$ with $B\ne0$, let $G$ be the support of $\beta(B)$. Then $uU_i\eta=0$ for $i\in G$. But $\operatorname{span}\{U_i:i\in G\}$ contains every $CB$ by reconstruction. Take $x$ with $Bx\ne0$. The vectors $CBx$ span $V$, so the $U_ix$ for $i\in G$ do too. By our choice of $\eta$, the $U_i\eta$ span $V$ and $u=0$. In particular, multiplication $M_*\times B_0\to K^I$ has no zero divisors. This injectivity coexists with the zero matrix product above because saying the *sum* of the weighted output matrices vanishes is weaker than saying each weight vanishes.

## Restricting one more direction

Let $U=\ker f$ be a generic hyperplane of rows, so $\dim U=3$. The functional $f$ is represented by a column. Define

$$
 M=m(U),\quad D=(N:M),\quad Z=(B_0:M),\quad E=MD,
 \qquad (d,z,e)=(\dim D,\dim Z,\dim E).
$$

Use a star for the same constructions with $M_*$ in place of $M$. In particular $Z_*\subseteq Z$ and $z_*\le z$. The term *projected* refers to restricting the row directions to $U$. We will compare the dimension of $Z$ on many different hyperplanes with the fixed dimension of $Z_*$.

We will often arrange $\mathbf1\in M$. Given $u_0\in U$ such that every coordinate of $c=m(u_0)$ is nonzero, replace

$$
 (U_i,V_i,W_i)\longmapsto(c_i^{-1}U_i,V_i,c_iW_i).
$$

The individual summands of the trilinear identity do not change. The spaces $M,B_0,N$ become $c^{-1}M,B_0,cN$. Hence $D,Z,E$ become $c^2D,cZ,cE$, and all dimensions are unchanged. Here multiplication by an invertible word is an automorphism of the **vector space** of words. There is no need for the same $u_0$ to work on different hyperplanes. [Projected](../Projected.lean#L24) and [RawCenter](../RawCenter.lean#L16) distinguish chart coordinates from the original ones.

## The dimension inequality

**Lemma.** For every such hyperplane with a full-support word in $M$,

$$
 d+z\ge 6.
$$

**Proof.** Use the rescaling and write $M=\langle \mathbf1,x,y\rangle$. For any subspace $L$ of $K^I$, form the linear map

$$
 F_L:L^3\longrightarrow K^I\oplus K^I,\qquad
 (s,t,v)\longmapsto(t-xs,v-ys).
$$

Its kernel consists of the triples $(s,xs,ys)$ with $s\in(L:M)$, so its image has dimension $3\dim L-\dim(L:M)$.

Equip $K^I\oplus K^I$ with the nondegenerate alternating form
$\omega((p,q),(r,s))=\langle p,s\rangle-\langle q,r\rangle$.
The images of $F_N$ and $F_{B_0}$ are orthogonal for this form. Indeed, the terms containing $xy$ cancel, and each remaining term pairs a word of $N$ with a product of one of $\mathbf1,x,y$ and a word of $B_0$. All such terms vanish. Consequently

$$
 (3\cdot16-d)+(3\cdot12-z)\le 2\cdot39.
$$

Rearrangement proves the claim. This is the [alternating form argument in MMRank](https://github.com/AIV5/mmrank21/blob/d61cecdb1893b34b582bf9ad34ba0e39385328a5/MMRank/ConductorAlternatingBound.lean#L116).

A first upper bound illustrates the opposite pressure on $Z$. Since $\mathbf1\in M$, we have $Z\subseteq B_0$. If $Z\ne0$, the product $M\times Z$ has no zero divisors. Over an algebraically closed field this gives $\dim MZ\ge \dim M+\dim Z-1$. Indeed, the projectivized kernel of the linear map $M\otimes Z\to MZ$ misses the projective variety of decomposable tensors. That variety has dimension $(\dim M-1)+(\dim Z-1)$, strictly below the codimension of any projective linear space missing it. The inequality is also immediate when the kernel is zero. Since $MZ\subseteq B_0$, this gives $z\le10$. The same argument with four row directions yields $z_*\le9$. See [Reduction39](../Reduction39.lean#L18) for the latter calculation and its formal growth lemma.

## Reading the conductors as matrices

The scalar inequality is useful because both conductors also determine matrices. For $q\in Z$ and $p\in D$, uniquely define

$$
 \beta(B_q(u))=m(u)q,\quad B_q(u)\eta=0,\qquad
 \gamma(C_p(u))=m(u)p \qquad(u\in U).
$$

Existence is the definition of the conductor, and uniqueness follows from injectivity. Each construction is bilinear in its two arguments. Interchanging $u,v$ leaves the product $m(u)q\,m(v)p$ unchanged. Reconstruction of $CB$ therefore gives

$$
 C_p(v)B_q(u)=C_p(u)B_q(v).
$$

The same law holds on the full row space with full conductors. [MMRank's two-conductor law](https://github.com/AIV5/mmrank21/blob/d61cecdb1893b34b582bf9ad34ba0e39385328a5/MMRank/SecondConductor.lean#L46) is the corresponding unrestricted identity. The restricted version follows by the same computation.

For $q\in Z_*$ and $x\in V$, form the linear operator $u\mapsto B_q(u)x$. Let $H$ be the span of these operators and put $t_*=\dim H$. Write $T_h$ for the operator with parameter $h\in H$. The **evaluation space** at $u$ is $\{T_hu:h\in H\}$. The dimension $t_*$ counts operators, while $z_*$ counts words. The two integers can differ.

The dual description uses the map

$$
 (u,b)\longmapsto \big(q\longmapsto b B_q(u)\big),
$$

where $b$ is a row. Pairing the right side with $x$ gives $b(B_q(u)x)$. In particular the kernel in $b$ at fixed $u$ is the annihilator of the evaluation space. This elementary duality explains the passage between responses and column maps in [FullSecond](../FullSecond.lean#L16), [PhysicalColumns](../PhysicalColumns.lean#L21), [FourReadings](../FourReadings.lean#L18) and [ThreeFull40](../ThreeFull40.lean).

Finally, restricting any full column map to $U$ and applying the preceding symmetry shows

$$
 C_p(v)T_hu=C_p(u)T_hv \qquad(u,v\in U).
$$

Applying a fixed row to this vector equation gives symmetric scalar forms. Later, when only three full column maps remain, these identities will constrain how a hyperplane can move. For now we have a concrete reason to compare the two conductors. Their **dimensions** cannot both be small, and every one of their **elements** participates in a common family of symmetry equations.

---

Continue to [Chapter 2. Choosing the parameters](choices.md).
