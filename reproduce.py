"""Rebuild the mathematical checks without an optimizer or any private files."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIMARY = [
    ("checks/geometry.py", "GEOMETRY_PASS"),
    ("checks/tail.py", "OUTER_LOSS_PASS"),
    ("checks/counts.py", "DIRECTION_COUNTS_PASS"),
    ("checks/exterior.py", "EXTERIOR_EXACT_PASS"),
    ("checks/kernel.py", "R140_PASS"),
    ("audit/ordered.py", "ORDERED_LOCAL_PASS"),
]
CROSS = [
    ("audit/independent.py", "SECOND_R140_PASS"),
    ("audit/cubic.py", "NO_SERIES_PASS 73716"),
    ("audit/reverse.py", "REVERSE_PASS"),
    ("audit/rodrigues.py", "RODRIGUES_PASS"),
]


def check_files():
    """The manifest is for bitwise reproducibility, separate from validity checks."""
    seen = set()
    for line in (HERE / "SHA256SUMS").read_text("utf-8").splitlines():
        h, f = line.split("  ", 1)
        path = (HERE / f).resolve()
        assert HERE in path.parents and f not in seen
        assert hashlib.sha256(path.read_bytes()).hexdigest() == h, f"Changed input: {f}"
        seen.add(f)
    required = {
        "cert/coeff.json",
        "cert/coverage.json",
        "cert/univariate.json",
        "cert/exterior.json",
        "requirements.lock",
        "reproduce.py",
        "checks/bernstein.py",
        "checks/series.py",
        "audit/peer.py",
        "audit/triple.py",
        "audit/triples.py",
    }
    assert required | {f for f, _ in PRIMARY + CROSS} <= seen
    print("SHA256_PASS", len(seen), flush=True)


def verify_trace(log):
    expected = json.loads((HERE / "cert/coverage.json").read_bytes())
    rows = re.findall(r"^([UP]\d+) (\d+) max-depth (\d+) .*? ([a-f0-9]{64})$", log, re.M)
    actual = {k: dict(nodes=int(n), depth=int(d), traversal=t) for k, n, d, t in rows}
    assert len(rows) == len(actual) == 199 and actual == expected
    for tag, roots, nodes in (("U", 128, 72590), ("P", 71, 30275)):
        counts = [z["nodes"] for k, z in actual.items() if k.startswith(tag)]
        assert len(counts) == roots and sum(counts) == nodes
        print(tag, roots, "roots", nodes, "nodes", flush=True)
    print("ALL_TRAVERSALS_PASS", flush=True)


def run(args):
    check_files()
    if args.check_only:
        return
    if sys.version_info[:2] != (3, 12):
        raise SystemExit("Use CPython 3.12 for the recorded environment.")
    if not args.stdlib:
        import flint

        assert flint.__version__ == "0.9.0"
    print(
        "CPython",
        sys.version.split()[0],
        "assertions on",
        "standard library only" if args.stdlib else "python-flint 0.9.0",
        flush=True,
    )

    def task(check):
        prog, end = check
        print("START", prog, flush=True)
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-u"]
        if check in PRIMARY:
            cmd.append("-S")
        r = subprocess.run(cmd + [prog], cwd=HERE, capture_output=True, encoding="utf8")
        if r.returncode or end not in r.stdout.splitlines():
            print(r.stdout[-2000:], r.stderr, file=sys.stderr, flush=True)
            raise RuntimeError("Failed: " + prog)
        if prog == "checks/kernel.py":
            verify_trace(r.stdout)
        if prog == "audit/independent.py":
            assert "independent triple count 72590" in r.stdout.splitlines()
            assert "independent pair count 30275" in r.stdout.splitlines()
        if args.logs:
            (args.logs / (Path(prog).stem + ".log")).write_text(
                r.stdout, encoding="utf8", newline="\n"
            )
        print("PASS", prog, flush=True)

    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    # Schedule the longest checks first. Each job uses a separate interpreter.
    checks = [PRIMARY[4]] + ([] if args.stdlib else CROSS) + PRIMARY[:4] + PRIMARY[5:]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(task, checks))
    print("CERTIFICATE_PASS  pi^3/105 <= Delta_7 <= 63274791/200000000 = 0.316373955")
    print("Historical difference = 106913246361199181/50000000000000000000")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are mandatory.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=3, choices=range(1, 11))
    ap.add_argument("--logs", type=Path, help="optional directory for full child stdout")
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--check-only", action="store_true", help="check manifest only")
    modes.add_argument("--stdlib", action="store_true", help="main proof, no downloads")
    modes.add_argument(
        "--installed", action="store_true", help="use installed python-flint 0.9.0"
    )
    args = ap.parse_args()
    if args.stdlib or args.installed or args.check_only:
        run(args)
    else:
        if sys.version_info[:2] != (3, 12):
            raise SystemExit("Use CPython 3.12.")
        check_files()
        with TemporaryDirectory(prefix="d7-") as td:
            subprocess.run([sys.executable, "-I", "-m", "venv", td], check=True)
            py = Path(td) / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
            subprocess.run(
                [
                    str(py),
                    "-I",
                    "-m",
                    "pip",
                    "install",
                    "--disable-pip-version-check",
                    "--only-binary=:all:",
                    "--no-deps",
                    "--require-hashes",
                    "-r",
                    str(HERE / "requirements.lock"),
                ],
                check=True,
            )
            subprocess.run(
                [
                    str(py),
                    "-I",
                    "-B",
                    str(Path(__file__).resolve()),
                    "--installed",
                    *sys.argv[1:],
                ],
                check=True,
            )
