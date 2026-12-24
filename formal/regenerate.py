"""Recreate the generated Lean inputs from the public sources in an isolated directory.

This is a reproducibility check. All results, including the choice and coverage
of the subdivisions, are separately checked by Lean in a normal source build.
"""

import argparse
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STEPS = [
    "lean_counts",
    "lean_pd",
    "lean_laguerre",
    "lean_moments",
    "lean_single",
    "xgen",
    "pbase",
    "psearch",
    "pgen",
    "pseed",
    "pcomplete",
    "twords",
    "tsearch",
    "twork",
    "tcomplete",
]
CHILD = """import sys, runpy
from pathlib import Path
path = Path(sys.argv[1])
sys.path.insert(0, str(path.parent))
sys.argv = [str(path)]
runpy.run_path(str(path), run_name='__main__')
"""


def check_literal_data():
    """Re-expand the signed triangle table and compare the literal scalars.

    Kernel checking of the bound uses the actual constants in the Lean files.
    This test additionally connects their exact values to the archival JSON.
    """
    import json
    import re
    from fractions import Fraction as Q
    from itertools import product

    cert = json.loads((ROOT / "cert/coeff.json").read_bytes())
    src = ROOT / "formal/SpherePacking7"

    def read(name):
        return (src / (name + ".lean")).read_text(encoding="utf8")

    table = read("TriangleData").split("def coeff :", 1)[1].split("set_option", 1)[0]
    pairs = re.findall(r"\((-?\d+), (-?\d+)\)", table)
    assert len(pairs) == 64 and len(cert["H"]) == 40
    for (i, j, k), values in zip(product(range(4), repeat=3), pairs, strict=True):
        key = f"{min(i, j)}{max(i, j)}{k}"
        assert list(map(int, values)) == cert["H"][key], key

    def fraction(x):
        num, den = x.split("/")
        den = den.strip("() ")
        base, _, exponent = den.partition("^")
        factor = 1
        if "*" in base:
            factor, base = base.split("*")
        return Q(int(num), int(factor) * int(base) ** int(exponent or 1))

    def rhs(name, field):
        return (
            read(name)
            .split("def " + field + " :", 1)[1]
            .split(":=", 1)[1]
            .splitlines()[0]
            .strip()
        )

    assert Q(cert["goal"]) == fraction(rhs("Basic", "U"))
    assert Q(cert["theta"]) == fraction(rhs("Constants", "theta"))
    assert Q(cert["bump"]) == fraction(rhs("Blocks", "bump"))
    prices = rhs("Blocks", "price").removeprefix("![").removesuffix("]").split(",")
    assert list(map(Q, cert["price"])) == list(map(fraction, prices))
    assert Q(cert["T"]) == 7
    c = list(map(Q, cert["c"]))
    assert sum(c) == fraction(rhs("Constants", "gSelf"))
    assert sum(c[::2]) - sum(c[1::2]) == fraction(rhs("Constants", "pSharp0"))
    print(
        "LITERAL_DATA_PASS",
        len(pairs),
        "ordered triangle entries and exact scalars",
        flush=True,
    )


def expected_files():
    names = set(
        "Counts DData LagData PairComplete PairReplay R140M RadialBasis SignDual SignPlain TriMoments TripleComplete TripleReplay XData".split()
    )
    for prefix, size in (("R140A", 5), ("R140B", 3), ("DCert", 4)):
        names.update(f"{prefix}{i}" for i in range(size))
    for prefix, size in (
        ("PWords", 8),
        ("PWork", 22),
        ("PStart", 8),
        ("TWords", 16),
        ("TWork", 34),
    ):
        names.update(f"{prefix}{i:02d}" for i in range(size))
    return names


def run(out):
    sources = out / "formal" / "SpherePacking7"
    scripts = out / "formal" / "scripts"
    sources.mkdir(parents=True)
    (out / "tmp").mkdir()
    for part in ("checks", "audit", "cert", "formal/scripts"):
        shutil.copytree(
            ROOT / part,
            out / part,
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
        )
    start = time.monotonic()
    for entry in STEPS:
        print("Generating", entry, flush=True)
        subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                "-u",
                "-X",
                "utf8",
                "-c",
                CHILD,
                str(scripts / (entry + ".py")),
            ],
            check=True,
            cwd=out,
        )
    errors = []
    files = sorted(sources.glob("*.lean"))
    for f in files:
        released = ROOT / "formal/SpherePacking7" / f.name
        if not released.is_file() or released.read_bytes() != f.read_bytes():
            errors.append(f.name)
    if errors:
        raise SystemExit("Generated files differ: " + ", ".join(errors))
    delta = {f.stem for f in files} ^ expected_files()
    if delta:
        raise SystemExit(f"Generated file list differs: {delta}")
    print(
        "REGENERATION_PASS",
        len(files),
        "files",
        round(time.monotonic() - start, 1),
        "seconds",
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--output", type=Path, help="Keep the generated files in this new directory"
    )
    args = p.parse_args()
    if not __debug__ or sys.version_info[:2] != (3, 12):
        p.error("Use CPython 3.12 with assertions enabled.")
    import flint

    if flint.__version__ != "0.9.0":
        p.error("Use python-flint 0.9.0.")
    check_literal_data()
    if args.output:
        dest = args.output.resolve()
        if (ROOT / "formal/scripts").resolve() in dest.parents:
            p.error("The output must lie outside the generator directory.")
        dest.mkdir(parents=True, exist_ok=False)
        run(dest)
    else:
        with tempfile.TemporaryDirectory(prefix="sphere-packing-7d-") as d:
            run(Path(d))


if __name__ == "__main__":
    main()
