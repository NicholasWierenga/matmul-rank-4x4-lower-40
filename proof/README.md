# Why 39 products cannot suffice

**Theorem.** Every exact bilinear algorithm for multiplying two $4\times4$ complex matrices uses at least **40 products** of linear forms.

One product takes a linear combination of entries of the first matrix and a linear combination of entries of the second and multiplies the two numbers. Additions, multiplication by constants and linear recombination of the products are free in this model. One product can be used in all sixteen output entries. We must rule out every way of making 39 such products work at once.

## The idea in one calculation

Suppose we had a formula with 39 terms. Each input matrix gives a list of 39 numbers. So does each linear test of the output. In this language, ordinary coordinatewise multiplication of lists encodes the products made by the algorithm.

There are many pairs of nonzero matrices whose product vanishes. Fix a nonzero column $\eta$ and use the trace convention in which the output is $BA$. If $A=\eta u$ for a row $u$ and $B\eta=0$, then $BA=0$. The first input varies in four dimensions and the second in twelve. Every one of the sixteen independent output tests must give zero on every such pair.

Now restrict $u$ to a three-dimensional space. Let $M$ be the resulting space of lists from the first input, $B_0$ the twelve-dimensional space from the second input, and $N$ the sixteen-dimensional space from the output tests. Consider the spaces

$$
 D=\{x:Mx\subseteq N\},\qquad Z=\{y:My\subseteq B_0\}.
$$

These are called *conductors*. They record all the ways a single list can turn the whole family $M$ into lists of the required kind.

The vanishing identities give an alternating pairing argument in dimension $2\cdot39$. If $d=\dim D$ and $z=\dim Z$, it yields

$$
 (3\cdot16-d)+(3\cdot12-z)\le 2\cdot39,\qquad d+z\ge6.
$$

Every product saved lowers the ambient dimension in this count by two. For example, with 40 terms the same calculation gives only $d+z\ge4$. With 39 it forces at least six dimensions of simultaneous multiplication identities. Each one can be read back as an identity between matrices. The rest of the proof shows why these matrices cannot exist. A crucial step is to compare what happens on many different three-dimensional spaces of rows, keeping the original formula fixed.

## How the argument fits together

We first eliminate $z\ge5$. At $z=4$ we obtain three independent operators on a four-dimensional space. At each nonzero vector their values span at least a plane. Yet a symmetry forces one operator to send an entire hyperplane into one such plane. Algebraic derivatives let us vary that hyperplane and rule out both possible ranks of the operator.

This leaves $z\le3$ uniformly, including after cyclically rotating the tensor. That uniform statement gives new restrictions on a different choice of the auxiliary parameters. It excludes $z=0,1,2$, then both alternatives for $z=3$. The argument would be circular if we used the uniform bound on a rotation before proving it.

## How to read this proof

The chapters give a mathematical proof using explicitly cited intermediate lemmas. Major dimension counts, the choices of generic parameters, and the last operator contradictions are worked out in the text. Many technical sublemmas are stated where used and linked to their proofs in Lean. The text is a companion to the formal derivation. It does not reproduce every sublemma in prose.

For a first reading, start with the reconstruction identities and the dimension inequality. Then read the final assembly to see where each case enters. For a more focused example, the chapters on extending a row and excluding the last two ranks give a linear algebra argument starting from the pole lemma.

## Notation

The field $K$ is algebraically closed, uncountable and of characteristic zero after scalar extension. We write $V=K^4$ and identify a vector with its coordinate functional using the bilinear dot product. Thus a row written $u$ may appear as $u^{\mathsf T}$ when its coordinates have been written as a column. The symbol $\eta u$ always denotes an outer product when $u$ is a row.

The multiplier space $M$ has dimension three. The conductors $D,Z$ have dimensions $d,z$, and their associated product $E=MD$ has dimension $e$. A star indicates the corresponding construction with all four row directions. A subscript $f$ specifies the hyperplane $\ker f$. The space $H$ of full column maps has dimension $t_*$. When a chapter switches to local notation, it defines those symbols afresh.

## Chapters

1. [From a short formula to two conductors](conductors.md)
2. [Choosing the parameters](choices.md)
3. [The rectangular input and column support](rectangular.md)
4. [Eliminating dimensions five and above](large.md)
5. [Four words force three full column maps](four.md)
6. [Excluding a rank-one map](one.md)
7. [Finding a plane of evaluations](pole.md)
8. [Extending the row identity](stability.md)
9. [The last two ranks](ranks.md)
10. [The small second conductors](small.md)
11. [The three-dimensional case](three.md)
12. [Completing the proof](conclusion.md)

[Download the typeset proof](rank40.pdf) · [Formal theorem](../Rank40Solution.lean) · [Reproduction instructions](../README.md)
