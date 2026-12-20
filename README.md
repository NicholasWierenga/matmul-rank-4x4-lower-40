# Exact rank of 4 × 4 matrix multiplication is at least 40

[Solution.lean](Solution.lean) contains the theorem `MatrixRankCertificate.exactLower40`. It quantifies over every length and all three arrays of complex coefficients. It states that any arrays satisfying the coefficient identities for matrix multiplication use at least 40 terms. Coefficients may vanish. This result concerns exact rank over ℂ. It leaves border rank open. See [the proof guide](METHOD.md) for the mathematical argument and a map of the Lean declarations.

[StatementCheck.lean](StatementCheck.lean) imports only the reference statement and proves equivalence by `Iff.rfl`. [AsStated.lean](AsStated.lean) applies the result directly to the reference statement. The copy of [MatMulRank.lean](LeapsInBounds/Statements/MatMulRank.lean) comes from [the pinned Leaps in Bounds commit](https://github.com/daniel-munro/leaps-in-bounds/blob/1e83f5e71666296e64e27e6d056de98c50cc5958/formal/LeapsInBounds/Statements/MatMulRank.lean). See [target.json](target.json) for its hash and [LEAPS-LICENSE.txt](LEAPS-LICENSE.txt) for the license of that file.

## Reproducing the result

Use Python 3.10 or newer, Git and [elan](https://github.com/leanprover/elan) in a clean checkout. A short path outside a synced directory is useful on Windows. On that platform use `python` in place of `python3` if necessary.

```sh
python3 check.py --sources-only
python3 check.py --cache
```

The first command only checks local files. The second fetches the pinned dependencies, checks their Git revisions, fetches the relevant Mathlib cache, builds the target, audits the axiom lists and runs `lake env leanchecker --fresh -v AsStated`. This checks the full import tree with Lean's own kernel. [Audit.lean](Audit.lean) names the three declarations inspected. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A successful run produces `check.log` and `verification-report.json`.

[KernelTarget.lean](KernelTarget.lean) elaborates with only Lean imported. It loads the compiled proof as data, checks the source modules of the trusted declaration and both results, and builds the expected expression from the constant name and the four numerals. It asks the kernel to compare types and traverses the declaration bodies to check their axioms separately. This complements the fresh replay. These checks all use Lean's own kernel.

The project pins Lean 4.35.0-rc2 and exact dependency revisions. Avoid upgrading them when reproducing this version. There are 1200 local proof modules plus statement and audit files. Allow several hours for a cold build. To cap concurrency on a shared machine, set `LEAN_NUM_THREADS` to e.g. `5`. The source archive excludes compiled objects. On a retry with the Mathlib cache already installed, omit `--cache`. The script reuses valid build outputs and always runs the fresh replay unless explicitly told to skip it.

## Preparing the Leaps in Bounds contribution

The proof exceeds the site's 500 kB limit. The [external Lean certificate instructions](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/README.md#attestations) allow the evidence and checker to live at a fixed commit in a separate public repository. The certificate uses an attestation. The site decides acceptance and status. An accepted external attestation and a verification by the site are distinct statuses.

1. Put this directory at the root of the public evidence repository. Keep the files and line endings unchanged. Save the full commit hash.
2. Have the verifier run the full check on that commit. The name in the attestation must identify the person or organization that actually performed the check. Independent checking is preferable.
3. In the checked repository, replace the sample arguments with actual values. The script uses the UTC date, so generate the file on the day of submission.

```sh
python3 certificate.py --preview
python3 certificate.py --submitter GITHUB_LOGIN --attested-by "ACTUAL VERIFIER" --proof-repo OWNER/REPOSITORY --proof-commit FULL_40_CHARACTER_SHA
```

4. Copy `submission/certificates/matmul-rank/matmul-rank-4-4-4-lower-40.yml` to `certificates/matmul-rank/` in a checkout of [leaps-in-bounds](https://github.com/daniel-munro/leaps-in-bounds). Check the public links, review the credit and proof notes, and confirm the [current record](https://leapsinbounds.org/constants/matmul-rank-4-4-4/). The pull request only needs the certificate YAML. Leave the trusted statement and verification manifest unchanged. If the check is run from a checkout without a public remote, the public repository must still contain the exact checked commit before submission.

Neither script publishes evidence, opens a pull request or contacts maintainers. Site acceptance, discovery credit and independent review are separate from the local Lean result.
