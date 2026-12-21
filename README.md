# Exact complex 4 × 4 matrix multiplication needs at least 40 products

Every exact bilinear algorithm for multiplying two complex 4 × 4 matrices uses at least 40 products of linear forms. It may reuse each product in all 16 outputs. Coefficients can be arbitrary complex numbers, including zero. The proof leaves the exact minimum and border rank open.

This branch prepares [the original verified proof](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40/tree/99503fa14d84ca96aa90f45268038457992a8260) for independent checking. The [Leaps in Bounds certificate](https://github.com/daniel-munro/leaps-in-bounds/pull/631) refers to that original commit. The local checks described here do not establish registry acceptance.

[Written proof](proof/README.md) · [Proof guide](METHOD.md) · [Original typeset proof](proof/rank40.pdf) · [Provenance and review](formalization.yaml)

## What to check

1. [Rank40Challenge.lean](Rank40Challenge.lean) gives the complete proposition using just two Mathlib imports. Its single deliberate `sorry` marks the theorem to be checked. Read the indices as the coefficient of `A[i,j] B[j′,k]` in output entry `(i′,k′)`. Multiplication requires that coefficient to be one exactly when `j = j′`, `k = k′` and `i′ = i`. The six independent indices give 4,096 identities.
2. [Rank40Solution.lean](Rank40Solution.lean) proves `MatrixRankCertificate.exactLower40` via [RankForty.lean](RankForty.lean). Its import closure includes all 1,200 local proof modules. Neither the challenge nor the site definition is an input to the proof. [comparator.json](comparator.json) selects just this theorem. The two modules have distinct names from MMRank's own comparison files.
3. [StatementCheck.lean](StatementCheck.lean) proves by `Iff.rfl` that the proposition is the [reference lower bound](LeapsInBounds/Statements/MatMulRank.lean). [AsStated.lean](AsStated.lean) applies the proof directly to `LeapsInBounds.MatMulRank.LowerBound 4 4 4 40`. [target.json](target.json) records the original statement's source and SHA-256 digest.

## Reproduction

Use Git, Python 3.10 or newer and [elan](https://github.com/leanprover/elan). Keep the pinned toolchain, manifest and line endings. Allow time for the first build. On a shared machine `LEAN_NUM_THREADS=4` is a reasonable starting point.

```sh
python3 check.py --sources-only
python3 check.py --cache
```

The first command verifies the file inventory offline. The second obtains the dependencies and relevant Mathlib cache, checks their revisions, compiles `AsStated`, runs the [axiom audit](Audit.lean), and replays the import closure with `lake env leanchecker --fresh -v AsStated`. [KernelTarget.lean](KernelTarget.lean) imports only Lean at elaboration time. It checks declaration origins and the two theorem types against the trusted constant applied to 4, 4, 4 and 40. It also walks the proof dependencies. A full pass writes `check.log` and `verification-report.json`. Omit `--cache` if the cache is already available.

### Independent comparison

In a Linux environment with bubblewrap and user namespaces available, use the toolchain's [Comparator](comparator.json) to compare the two declarations in separate Lean environments.

```sh
lake build Rank40Solution
lake comparator --config comparator.json
```

Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The ordinary Comparator invocation uses Lean's kernel and requests NanoDa. [Palomar's workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92) additionally compiles a protected copy of the challenge against canonical libraries and requires con-ron to accept the exact solution export. A local replay provides evidence about this proof. The registry runs its own checks on a fixed snapshot.

## Changes from the original proof

The Lean version remains `v4.35.0-rc2`. Mathlib and [YangBounds](https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean) retain their revisions. [MMRank](https://github.com/AIV5/mmrank21/tree/d61cecdb1893b34b582bf9ad34ba0e39385328a5) moved to its module-system version. The [manifest](lake-manifest.json) records the external package revisions.

The [26 imported YangBounds sources](YangBounds/README.md) are bundled byte for byte at the same upstream revision. The project builds them as a local library so all required write operations stay within the build directories available to Palomar. This avoids [the nested Git package issue](https://github.com/PalomarRegistry/PalomarSubmission/issues/190). YangBounds selects Lean 4.36.0 on its own. Here it uses the original proof's root Lean and Mathlib versions. Run Lake commands at this repository's root.

All local Lean sources use the module system. Of the 1,200 proof modules listed in [source-map.json](source-map.json), 1,198 retain the original bodies byte for byte. Two arguments replace lemmas removed by the MMRank update.

- [Kernel.lean](Kernel.lean) moves a factor across the coordinate pairing and bounds the dimension of the orthogonal complement.
- [OneRefined40.lean](OneRefined40.lean) derives the needed growth estimate by applying the two-conductor inequality to the dual space and its full annihilator.

Neither change adds a hypothesis. The statement in the challenge and solution is identical to the original theorem statement. The Markdown chapters link to the updated source lines. The PDF retains its original references.

## Credit and terms

Nicholas Wierenga is the author and responsible maintainer. OpenAI Codex agents developed the mathematics and Lean proofs under human direction. The proof builds on Andrey Ivanov's MMRank and Justus Jeserigk's YangBounds, including results of Jason Yang. See [formalization.yaml](formalization.yaml) for details.

The original contributions in this snapshot use the [MIT License](LICENSE). Daniel Munro's [reference statement](https://github.com/daniel-munro/leaps-in-bounds/blob/1e83f5e71666296e64e27e6d056de98c50cc5958/formal/LeapsInBounds/Statements/MatMulRank.lean) retains its [own MIT notice](LEAPS-LICENSE.txt). YangBounds retains its [Apache 2.0 license](YangBounds/LICENSE). External dependencies retain their respective licenses.
