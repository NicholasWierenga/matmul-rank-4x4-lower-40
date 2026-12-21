"""Build the single external Lean certificate locally. Does not publish anything."""
import argparse
import datetime as dt
import json
from pathlib import Path
import re
from hashlib import sha256
import subprocess

ROOT = Path(__file__).resolve().parent
t = json.loads((ROOT/"target.json").read_text(encoding="utf-8"))
n = t["value"]
name = f'{t["constant"]}-lower-{n}.yml'
dest = Path("certificates/matmul-rank")/name

def refuse(s):
    raise SystemExit(s)

def git(*words):
    return subprocess.check_output(["git","-C",str(ROOT),*words])

def render(owner_repo, commit, submitter, checked_by, date):
    url = f"https://github.com/{owner_repo}/blob/{commit}"
    q = json.dumps
    return f"""constant: {t['constant']}
bound: lower
value: {n}
kind: lean
lean:
  url: {url}/Rank40Solution.lean
  theorem: {t['theorem']}
attestation:
  by: {q(checked_by)}
  checker: {url}/check.py
  evidence: {url}/AsStated.lean
  command: python3 check.py --cache
  notes: >-
    AsStated.lean applies Rank40Solution.lean's exactLower{n} directly to the pinned
    Leaps in Bounds statement. KernelTarget.lean checks the compiled theorem
    type against the trusted constant and numerals, and traverses dependencies
    for axioms. LeanChecker replays AsStated and its imports from an empty
    environment with Lean's own kernel.
submitted_by: {q(submitter)}
date: {date}
notes: >-
  An AI research team using OpenAI Codex developed and formalized this bound
  under human direction. The proof uses the MMRank and YangBounds libraries.
  It analyzes products of coefficient spaces and their conductors to rule
  out shorter exact formulas. Rank40Solution.lean states the complex coefficient
  equations using only Mathlib definitions. StatementCheck.lean proves
  the equivalence to LeapsInBounds.MatMulRank.LowerBound 4 4 4 {n} by Iff.rfl.
  The sources exceed the 500 kB in-repository limit.
"""

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--preview",action="store_true",help="Emit a non-submittable template to stdout")
    cli.add_argument("--submitter",help="GitHub username submitting this certificate")
    cli.add_argument("--attested-by",help="Who ran the complete check on the pinned evidence")
    cli.add_argument("--proof-repo",help="Public owner/repository containing this package at its root")
    cli.add_argument("--proof-commit",help="Full 40-character Git commit of the checked source")
    cli.add_argument("--out",type=Path,default=ROOT/"submission",help="Local output root for the PR overlay")
    a = cli.parse_args()
    if a.preview:
        print(render("OWNER/REPOSITORY","FULL_GIT_SHA","GITHUB_LOGIN","ACTUAL_VERIFIER","YYYY-MM-DD"),end="")
        return
    if not a.attested_by or not a.attested_by.strip():
        refuse("Supply the actual verifier with --attested-by.")
    account = r"(?=.{1,39}(?:/|$))[A-Za-z0-9](?:-?[A-Za-z0-9])*"
    if not re.fullmatch(account,a.submitter or ""):
        refuse("Supply your GitHub username with --submitter.")
    if not re.fullmatch(account+r"/[A-Za-z0-9_.-]+",a.proof_repo or ""):
        refuse("Supply the public owner/repository with --proof-repo.")
    if not re.fullmatch("[0-9a-f]{40}",a.proof_commit or ""):
        refuse("Supply the full lowercase Git SHA with --proof-commit.")
    report = ROOT/"verification-report.json"
    if not report.is_file():
        refuse("Run python3 check.py --cache first. A full successful replay is required to use this local attestation template.")
    data = json.loads(report.read_text(encoding="utf-8"))
    inventory = ROOT/"SHA256SUMS"
    if data["manifest_sha256"] != sha256(inventory.read_bytes()).hexdigest() or data["target"] != t or data["replayed"]!="AsStated":
        refuse("The replay report belongs to another proof.")
    if sha256((ROOT/"check.log").read_bytes()).hexdigest() != data["log_sha256"]:
        refuse("The verification log has changed. Run the complete check again.")
    if git("rev-parse","--show-prefix").strip():
        refuse("Place the checked proof package at the root of the evidence repository.")
    if git("show",a.proof_commit+":SHA256SUMS") != inventory.read_bytes():
        refuse("This commit does not have the checked source inventory.")
    tracked = set(git("ls-tree","-r","--name-only",a.proof_commit).decode().splitlines())
    for line in inventory.read_text(encoding="utf-8").splitlines():
        digest,path = line.split("  ",1)
        if path not in tracked or sha256((ROOT/path).read_bytes()).hexdigest()!=digest:
            refuse("Missing or changed evidence: "+path)
    if git("diff","--name-only",a.proof_commit,"--",".").strip():
        refuse("The working tree differs from the proof commit. Use a clean checkout for generating the certificate.")
    output = a.out/dest
    output.parent.mkdir(parents=True,exist_ok=True)
    with output.open("x",encoding="utf-8",newline="\n") as f:
        f.write(render(a.proof_repo,a.proof_commit,a.submitter,a.attested_by.strip(),
                       dt.datetime.now(dt.timezone.utc).date().isoformat()))
    print("Created",output)
    print("Verify that both GitHub links are publicly readable before opening a pull request.")

if __name__ == "__main__":
    main()
