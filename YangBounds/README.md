# YangBounds

This directory contains 26 unmodified Lean source files from [Justus Jeserigk's YangBounds library](https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds). They retain the [Apache License 2.0](LICENSE). The upstream repository is `Justus42/matmul-rank-n2m`, commit `53e9608398bbeaaa7b9306d5b732f23ff6997171`. Each file here corresponds to the file of the same name under `lean/YangBounds/` at that commit. The license is the upstream root license.

The rank-40 proof imports `YangBounds.Statements`, `YangBounds.Transponiert444` and `YangBounds.YangN3`. This directory includes those three modules and all the YangBounds modules they import, directly or indirectly. The project builds them as a local Lean library so Lake can put their compiled files in the root build directory. No generated objects are included.

[The project inventory](../SHA256SUMS) records the digest of each source file. [The formalization metadata](../formalization.yaml) describes the rectangular results used here.
