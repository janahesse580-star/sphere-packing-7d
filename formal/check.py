"""Build the whole library, run Lean's axiom audit and check the report.

Run with Python 3.12. Only the standard library is needed here. All compilation
and mathematical checking are performed by the locked Lean toolchain.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = "SpherePacking7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    f"{LIB}.{x}"
    for x in (
        "density_bounds",
        "packing_upper",
        "upper_bound",
        "lower_bound",
        "E7.packing",
        "E7.density",
        "E7.fundamental",
        "E7.cell_volume",
        "arbitrary_of_saturated_cubic",
        "cubic_upper",
        "period_assembly",
        "Fan.exterior_bound",
        "all_caps",
        "Spectral.spectral_bound",
        "R140.boundD",
        "boundP",
        "boundT",
    )
}
FORBIDDEN = re.compile(
    r"(?<!\w)(?:sorryAx|sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat"
    r"|implemented_by|unsafe|extern|run_tac|run_cmd)(?!\w)"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    """Account for every local proof module, including generated data."""
    files = [HERE / f"{LIB}.lean", *sorted((HERE / LIB).rglob("*.lean"))]
    edges = {}
    externals = set()
    for f in [*files, HERE / "Audit.lean"]:
        text = f.read_text("utf-8")
        found = FORBIDDEN.search(text)
        if found:
            raise SystemExit(f"Unexpected token {found.group()} in {f.name}")
        if f == HERE / "Audit.lean":
            continue
        name = ".".join(f.relative_to(HERE).with_suffix("").parts)
        imports = re.findall(r"(?m)^(?:public )?import ([\w.]+)\s*$", text)
        require(imports, f"Empty imports in {name}")
        edges[name] = set()
        for module in imports:
            if module.startswith("Mathlib."):
                externals.add(module)
            else:
                require(module.startswith(LIB + "."), f"Unexpected import {module}")
                edges[name].add(module)
    seen = set()

    def visit(n):
        if n in seen:
            return
        require(n in edges, f"Missing proof source {n}")
        seen.add(n)
        for m in edges[n]:
            visit(m)

    visit(LIB)
    require(set(edges) == seen, f"Unreachable files: {set(edges) - seen}")
    print(
        "IMPORTS_PASS",
        len(files) - 1,
        "local modules plus the library root",
        flush=True,
    )
    return sorted(externals)


def dependencies(manifest, logs):
    """Verify the actual dependency checkouts against the input lock file."""
    require(
        manifest == (HERE / "lake-manifest.json").read_bytes(),
        "Lake changed the supplied manifest",
    )
    lock = json.loads(manifest)
    lines = []
    for entry in lock["packages"]:
        name, rev = entry["name"], entry["rev"]
        require(
            entry["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", rev),
            f"Expected a pinned Git revision for {name}",
        )
        work = HERE / lock["packagesDir"] / name
        require((work / ".git").exists(), f"Missing checkout of {name}")
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=work)
        require(head.decode().strip() == rev, f"Unexpected Git revision for {name}")
        diff = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"], cwd=work
        )
        require(not diff.strip(), f"Modified tracked files in dependency {name}")
        lines.append(f"{name} {rev}\n")
    (logs / "dependencies.log").write_text("".join(lines), "utf-8", newline="\n")
    print("DEPENDENCIES_PASS", len(lines), "pinned checkouts", flush=True)


def audit(log):
    text = (HERE / "Audit.lean").read_text("utf-8")
    expected = re.findall(r"(?m)^#print axioms ([\w.]+)\s*$", text)
    require(
        REQUIRED <= set(expected),
        f"Missing required declarations: {REQUIRED - set(expected)}",
    )
    require(len(expected) == len(set(expected)), "Duplicate audit requests")
    require(len(expected) == 927, "Incomplete 2.0.0 audit list")
    require(
        not re.search(
            r"(?im)\berror(?:\(|:)|sorryAx|native_decide|Lean\.ofReduce", log
        ),
        "Unacceptable audit output",
    )
    found = {}
    for name, values in re.findall(
        r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", log
    ):
        require(name not in found, f"Duplicate entry {name}")
        found[name] = {a.strip() for a in values.split(",") if a.strip()}
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms", log):
        require(name not in found, f"Duplicate entry {name}")
        found[name] = set()
    require(
        set(found) == set(expected), f"Report mismatch: {set(found) ^ set(expected)}"
    )
    for name, values in found.items():
        require(values <= ALLOWED, f"Unexpected axioms for {name}: {values - ALLOWED}")
    for name in (
        "Space",
        "IsPacking",
        "covered",
        "fraction",
        "upperDensity",
        "delta7",
        "U",
    ):
        require(f"def {LIB}.{name} :" in log, f"Missing printed definition {name}")
    for name in ("packing_upper", "density_bounds"):
        require(f"theorem {LIB}.{name} :" in log, f"Missing printed theorem {name}")
    print("AUDIT_PASS", len(found), "declarations", sorted(set.union(*found.values())))


def run(logs, tag, *command):
    print("+", *command, flush=True)
    start = time.monotonic()
    with (logs / (tag + ".log")).open("wb") as file:
        with subprocess.Popen(
            command, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        ) as proc:
            for line in proc.stdout:
                file.write(line)
                sys.stdout.buffer.write(line)
                sys.stdout.buffer.flush()
        require(proc.returncode == 0, f"{tag} failed, exit {proc.returncode}")
    print(tag, "passed in", round(time.monotonic() - start, 1), "seconds", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--cache",
        action="store_true",
        help="Get the upstream Mathlib cache before building",
    )
    p.add_argument(
        "--logs",
        type=Path,
        default=HERE / "results",
        help="Directory for the build and audit reports",
    )
    p.add_argument(
        "--threads",
        type=int,
        default=int(os.environ.get("LEAN_NUM_THREADS", "3")),
        help="Value of LEAN_NUM_THREADS",
    )
    args = p.parse_args()
    require(args.threads > 0, "Expected a positive thread count")
    os.environ["LEAN_NUM_THREADS"] = str(args.threads)
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    modules = sources()
    manifest = (HERE / "lake-manifest.json").read_bytes()
    if args.cache:
        run(logs, "cache", "lake", "exe", "cache", "get", *modules)
    run(logs, "version", "lake", "env", "lean", "--version")
    version = (HERE / "lean-toolchain").read_text("utf-8").strip().split(":v")[-1]
    require(
        ("version " + version + ",") in (logs / "version.log").read_text("utf-8"),
        "Unexpected Lean version",
    )
    dependencies(manifest, logs)
    run(logs, "build", "lake", "build")
    run(logs, "audit", "lake", "env", "lean", "Audit.lean")
    audit((logs / "audit.log").read_text("utf-8"))


if __name__ == "__main__":
    main()
