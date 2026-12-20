"""Verify pinned sources, compile the proof, check the statement and replay it."""
from __future__ import annotations
from hashlib import sha256
import argparse
import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TARGET = json.loads(Path("target.json").read_text(encoding="utf-8"))
VALUE = TARGET["value"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = ROOT/"verification-report.json"

def sha(p):
    return sha256(Path(p).read_bytes()).hexdigest()

def sources():
    manifest = Path("SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in manifest:
        digest, name = line.split("  ",1)
        if not (ROOT/name).is_file() or sha(name) != digest:
            raise SystemExit(f"Missing or changed file: {name}")
    actual = sha("LeapsInBounds/Statements/MatMulRank.lean")
    if actual != TARGET["statement_sha256"]:
        raise SystemExit("Trusted comparison file mismatch")
    print(f"Checked {len(manifest)} files, including the pinned statement.",flush=True)
    return sha("SHA256SUMS")

def run(argv,log,display=True):
    print("+", " ".join(argv),flush=True)
    print("+", " ".join(argv),file=log,flush=True)
    lines = []
    with subprocess.Popen(argv,cwd=ROOT,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,encoding="utf-8",errors="replace") as p:
        for line in p.stdout:
            log.write(line)
            log.flush()
            if display:
                print(line,end="",flush=True)
            lines.append(line)
        rc = p.wait()
    log.flush()
    if rc != 0:
        raise SystemExit(f"Command failed with status {rc}: {argv}")
    return "".join(lines)

def dependencies():
    locked = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    revisions = {}
    for package in locked["packages"]:
        name = package["name"]
        path = ROOT/".lake"/"packages"/name
        def git(*args):
            return subprocess.check_output(["git","-C",str(path),*args]).strip()
        head = git("rev-parse","HEAD").decode()
        if head != package["rev"] or git("status","--porcelain","--untracked-files=normal"):
            raise SystemExit("Need a clean checkout of the pinned dependency "+name)
        revisions[name] = head
    print(f"Checked {len(revisions)} clean dependency revisions.",flush=True)
    return revisions

def cache_roots():
    packages = ROOT/".lake"/"packages"
    files = list(ROOT.glob("*.lean")) + [ROOT/"LeapsInBounds/Statements/MatMulRank.lean"]
    for lib in (packages/"MMRank/MMRank",packages/"yang_bounds/lean/YangBounds"):
        files.extend(lib.rglob("*.lean"))
    pattern = re.compile(r"(?m)^\s*(?:public\s+)?import\s+(Mathlib\.[A-Za-z0-9_.]+)")
    return sorted({mod for f in files for mod in pattern.findall(f.read_text(encoding="utf-8-sig"))})

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only",action="store_true",help="Only verify the local file hashes")
    parser.add_argument("--cache",action="store_true",help="Ask Mathlib to fetch its cache before building")
    parser.add_argument("--skip-replay",action="store_true",help="Quick build and axiom audit, no attestation report")
    args = parser.parse_args()
    digest = sources()
    if args.sources_only:
        return
    start = dt.datetime.now(dt.timezone.utc)
    with open("check.log","w",encoding="utf-8") as log:
        version = run(["lake","env","lean","--version"],log).strip()
        pin = Path("lean-toolchain").read_text(encoding="utf-8").strip().split(":")[-1].lstrip("v")
        if pin not in version:
            raise SystemExit("Wrong Lean toolchain, expected "+pin)
        revisions = dependencies()
        if args.cache:
            run(["lake","exe","cache","get",*cache_roots()],log)
        run(["lake","build","+AsStated"],log)
        audit = run(["lake","env","lean","-j1","Audit.lean"],log)
        found = {}
        for base in ("sameStatement","exactLower","asStated"):
            theorem = f"MatrixRankCertificate.{base}{VALUE}"
            expr = re.escape("'"+theorem+"'") + r"\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
            matches = re.findall(expr,audit)
            if len(matches)!=1:
                raise SystemExit(f"Missing or ambiguous axiom report for {theorem}")
            axioms = set(s.strip() for s in matches[0].split(",") if s.strip())
            if not axioms <= AXIOMS:
                raise SystemExit(f"Unexpected axioms for {theorem}: {axioms-AXIOMS}")
            found[theorem] = sorted(axioms)
        kernel = run(["lake","env","lean","-j1","--run","KernelTarget.lean"],log)
        for base in ("exactLower","asStated"):
            msg = (f"Kernel type match for MatrixRankCertificate.{base}{VALUE} against "
                   f"LeapsInBounds.MatMulRank.LowerBound 4 4 4 {VALUE}")
            if msg not in kernel:
                raise SystemExit("Missing independent type check for "+base)
        walk = re.search(r"Walked (\d+) declarations\. Axioms",kernel)
        if not walk:
            raise SystemExit("Missing dependency scan")
        if args.skip_replay:
            print("Build and axiom check passed. Kernel replay was skipped.")
            return
        replay = run(["lake","env","leanchecker","--fresh","-v","AsStated"],log)
        if "replaying AsStated with --fresh" not in replay:
            raise SystemExit("Did not see the expected replay message")
    if sources()!=digest or dependencies()!=revisions:
        raise SystemExit("Source inventory changed during verification")
    result = {"started_utc":start.isoformat(), "finished_utc":dt.datetime.now(dt.timezone.utc).isoformat(),
              "manifest_sha256":digest, "target":TARGET, "toolchain":version,
              "axioms":found, "replayed":"AsStated", "log_sha256":sha("check.log"),
              "git_dependencies":revisions, "kernel_target":f"LeapsInBounds.MatMulRank.LowerBound 4 4 4 {VALUE}",
              "dependency_walk_count":int(walk.group(1))}
    REPORT.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("Checked the exact statement and replayed AsStated. Wrote "+REPORT.name)

if __name__ == "__main__":
    main()
