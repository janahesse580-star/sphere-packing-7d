"""Create source links for Audit.lean and a list of direct import edges.

The indexer recognizes this project's declaration layout. It is only a
navigation aid. The build and the audit are checked by Lean independently.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIB = "SpherePacking7"
IMPORT = re.compile(r"(?m)^(?:public )?import ([\w.]+)\s*$")
DECL = re.compile(
    r"^(?:@\[[^\]]+\] *)?"
    r"(?:(?:private|protected|noncomputable|public|partial|scoped|local|nonrec) )*"
    r"(?:abbrev|theorem|def|lemma|structure|inductive|class|alias) +([\w.']+)"
)


def locations(file, text, names):
    stack = []
    for i, line in enumerate(text.splitlines(), 1):
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        m = DECL.match(line)
        if m:
            name = ".".join([*stack, m.group(1)])
            names.setdefault(name, []).append((file, i))


def tables():
    names = {}
    edges = []
    files = [ROOT / f"{LIB}.lean", *sorted((ROOT / LIB).glob("*.lean"))]
    for f in files:
        rel = f.relative_to(ROOT)
        text = f.read_text("utf-8")
        mod = ".".join(rel.with_suffix("").parts)
        edges.extend((mod, dep) for dep in IMPORT.findall(text))
        locations(rel.as_posix(), text, names)
    audit = (ROOT / "Audit.lean").read_text("utf-8").splitlines()
    rows = []
    for i, line in enumerate(audit, 1):
        if line.startswith("#print axioms "):
            name = line.split()[2]
            if len(names.get(name, [])) != 1:
                raise SystemExit(f"Cannot locate a unique declaration for {name}")
            [(file, n)] = names[name]
            short = name.removeprefix(LIB + ".")
            rows.append(
                f"| [`{short}`]({file}#L{n}) | {Path(file).stem} "
                f"| [L{i}](Audit.lean#L{i}) |"
            )
    header = [
        "# Source index for the Lean audit",
        "",
        f"The {len(rows)} declarations below are listed in [audit order](Audit.lean). "
        f"All names have the prefix `{LIB}.`. Each name links to its definition. "
        "The last column links to the corresponding `#print axioms` command.",
        "",
        "For a shorter guide, see the [paper and proof map](../docs/proof-map.md). "
        "The [direct import list](imports.tsv) includes the library root and Mathlib imports. "
        "Use `python -I -B formal/index.py` at the repository root to check both files.",
        "",
        "| Declaration | Module | Audit |",
        "| --- | --- | --- |",
    ]
    tsv = ["module\timports", *[f"{a}\t{b}" for a, b in sorted(edges)]]
    print(len(files) - 1, "local proof modules,", len(edges), "edges,", len(rows), "links")
    return {
        "INDEX.md": "\n".join(header + rows) + "\n",
        "imports.tsv": "\n".join(tsv) + "\n",
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="Regenerate both documents")
    args = p.parse_args()
    for file, data in tables().items():
        path = ROOT / file
        if args.write:
            path.write_bytes(data.encode("utf-8"))
        elif path.read_bytes() != data.encode("utf-8"):
            raise SystemExit(f"Stale index: {file}")
    print("INDEX_PASS")


if __name__ == "__main__":
    main()
