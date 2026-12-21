# At least 40 products for 4 × 4 matrix multiplication

**Verification branch.** See the [branch guide](../README.md), [independent statement](../Rank40Challenge.lean) and [proved theorem](../Rank40Solution.lean) for the Palomar-compatible layout. The links and checkout instructions below refer to the original proof.

**Every exact bilinear algorithm for multiplying two complex 4 × 4 matrices uses at least 40 products of linear forms.** Products can be reused across all the outputs. The theorem places no restriction on the ranks, symmetries, or supports of the coefficient matrices.

[Read the written proof](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/README.md) · [Download the 74-page PDF](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/raw/main/proof/rank40.pdf) · [See the Lean theorem](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/Solution.lean)

## How the proof works

A hypothetical formula with 39 products would attach a list of 39 numbers to each input matrix. It would also give a list for every linear test of the output. Choosing inputs whose product is zero imposes simultaneous constraints on these three families of lists.

The key step is to vary a three-dimensional space of input directions. This forces two spaces of lists, called conductors, to have a combined dimension of at least six. Reading those lists back as matrices leads to incompatible dimension and symmetry conditions. The argument covers arbitrary exact formulas over the complex numbers. It does not settle border rank or give a 40-product algorithm.

| Reading path | Starting point |
| --- | --- |
| The central idea and notation | [Why 39 products cannot suffice](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/README.md) |
| The first dimension inequality | [From a short formula to two conductors](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/conductors.md) |
| The last operator argument | [A plane of evaluations](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/pole.md) · [The row identity](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/stability.md) · [The last two ranks](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/ranks.md) |
| How all cases fit together | [Completing the proof](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/main/proof/conclusion.md) |
| A shorter map of the formal development | [Proof guide](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/METHOD.md) |

The written chapters present the argument using cited lemmas and link to their Lean proofs. The complete formal derivation is in Lean. The exposition was added after the checked proof commit.

## Reproducing the original proof commit

With Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan), run the following in a fresh directory.

```sh
git clone https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40.git rank40
cd rank40
git checkout --detach 99503fa14d84ca96aa90f45268038457992a8260
python3 check.py --cache
```

Allow several hours for the first build. The script checks source and dependency hashes, compiles the result, compares the theorem types against the trusted constant with arguments 4, 4, 4 and 40, checks axiom dependencies, and replays the import closure through the Lean kernel. [Detailed instructions](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/README.md) are included with the pinned source.

[StatementCheck.lean](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/StatementCheck.lean) identifies the coefficient statement with the trusted definition by `Iff.rfl`. [AsStated.lean](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/AsStated.lean) proves `LeapsInBounds.MatMulRank.LowerBound 4 4 4 40`. The [Leaps in Bounds submission](https://github.com/daniel-munro/leaps-in-bounds/pull/631) links to the exact checked commit.

## Acknowledgments

This research and formalization used OpenAI Codex under human direction. It builds on Andrey Ivanov's [MMRank](https://github.com/AIV5/mmrank21/tree/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777) and [YangBounds](https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean). The [reference statement](https://github.com/daniel-munro/leaps-in-bounds/blob/1e83f5e71666296e64e27e6d056de98c50cc5958/formal/LeapsInBounds/Statements/MatMulRank.lean) is from Leaps in Bounds, with its [license](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/blob/99503fa14d84ca96aa90f45268038457992a8260/LEAPS-LICENSE.txt).
