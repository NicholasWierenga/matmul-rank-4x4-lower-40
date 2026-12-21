# Completing the proof

[Contents](README.md) · [Previous chapter](three.md) · [PDF](rank40.pdf)

The main point in assembling the proof is to get a bound **uniform in the formula** before making the last choice of a column. Here is the complete logical argument using the results of the preceding chapters.

## First pass through the dimensions

Suppose a complex decomposition of length at most 39 exists. By [the initial reduction](conductors.md), there is a formula $a$ with exactly 39 nonzero terms over an uncountable algebraically closed field $K$ of characteristic zero. We may use the [rectangular estimate](rectangular.md) for this field.

Temporarily consider **any** such formula $b$ over $K$. On a nonempty line-open set of columns, we have both the [preparation and the mixed contraction condition](choices.md). For each such column $\eta$, let $b'$ be the prepared rescaling, and let $S$ be its window of centers with constant projected dimension $z$. Write $z_*$ for its full dimension.

1. The [large-dimension argument](large.md) gives $z\le4$.
2. If $z=4$, the [four-dimensional argument](four.md) gives $z_*=4$ and $t_*=3$. The [rank-one exclusion](one.md) uses the mixed contraction condition, which survives rescaling. Each nonzero full column map now has rank at least two.
3. The [pole lemma](pole.md) supplies one typical center and compatible data there. The [row identity](stability.md) extends and its factors are stationary up to scale. The [two rank cases](ranks.md) exclude this configuration.

Hence $z\le3$, and $z_*\le z$ gives $z_*\le3$. This last bound holds in the original coordinates of $b$ because rescaling identifies the full conductors. We have proved that for every $b$ as above, some nonempty line-open set of columns has full second conductor dimension at most three. This is exactly the intermediate assertion called `bound` in [reduce_to_three_maps](../ReductionForty.lean#L25).

## Second pass, with cyclic rotation

Return to $a$. Choose a column $\eta$ in the simultaneous preparation, mixed contraction and inverse direction sets, free over the entries of $a$ and its twice-rotated formula as specified in [the parameter argument](choices.md). This is one choice, before rescaling. After its preparation, take the associated window $S$ with projected dimension $z$. The first pass gives $z\le3$.

The cyclic rotation also has 39 nonzero terms. Applying the uniform bound to it allows the [dense chart lemma](../NoPlane40.lean#L64) to use the moving center $f$ of the original formula as a column for the rotated one. In particular no assumption is made that the column $\eta$ already chosen lies in a previously prescribed generic set for the rotated formula. We choose $f$ from the appropriate intersection in forming the dense family.

Apply the dense chart lemma in each remaining dimension.

* On the refined charts in [the small-dimension argument](small.md), $d\le5$ implies $z\ge1$ since $d+z\ge6$. With $z\ge1$, the stronger [first conductor estimate](../NoFive40.lean#L30) gives $d\le4$, excluding $z=1$.
* For $z=2$, the [free low charts](../LowFreedom40.lean#L80) give a [fixed five-dimensional lift](../CommonLift40.lean#L131), contrary to [no_fixed_five](../LowFive40.lean#L349).
* Thus $z=3$. If $z_*=0$, the quadratic argument in [the last chapter](three.md) contradicts the resulting square dimension bound by [no_zero](../QuadraticLower40.lean#L328). For $z_*>0$, [no_positive](../NoPositive40.lean#L240) applies because its remaining regular case is excluded by [RegularCase.impossible](../RegularDone40.lean#L157).

This exhausts the integer possibilities for $z$. The assumed formula does not exist. Consequently

$$
 \boxed{R_{\mathbb C}(\langle 4,4,4\rangle)\ge40.}
$$

The conclusion excludes any use of 39 or fewer products in an exact bilinear algorithm. It does not supply an algorithm with 40 products or decide whether 47 products suffice.

## What is checked

The mathematical exposition invokes proved intermediate results, with links to their formal statements and proofs. The complete derivation is in Lean. In particular, no assumption about a generic family of decompositions enters the final theorem, and no intermediate estimate needs to be supplied as an axiom.

The two entry points [Narrow.absurd](../RankForty.lean#L20) and [lower40](../RankForty.lean#L33) discharge the last case and the original coefficient statement. In [StatementCheck](../StatementCheck.lean) the coefficient statement is definitionally equivalent to the imported reference. In [AsStated](../AsStated.lean) the theorem applies to that reference directly.

The proof was developed with OpenAI Codex under human direction. The conductor method and underlying formal library build on Andrey Ivanov's [MMRank](https://github.com/AIV5/mmrank21/tree/d61cecdb1893b34b582bf9ad34ba0e39385328a5). The rectangular inputs include [YangBounds](https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean). The target definition is from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/1e83f5e71666296e64e27e6d056de98c50cc5958/formal/LeapsInBounds/Statements/MatMulRank.lean).

The original [proof commit](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/tree/99503fa14d84ca96aa90f45268038457992a8260) uses Lean 4.35.0-rc2. The [verification script](../check.py) builds the result, runs the [kernel type comparison and axiom walk](../KernelTarget.lean), and replays the import closure from an empty environment using LeanChecker. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. For reproduction with Git, Python and elan installed, use `python3 check.py --cache` in that checkout. The [repository instructions](../README.md) give details.

---

[Return to the contents](README.md) · [Check the theorem](../README.md)
