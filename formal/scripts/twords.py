"""Emit the top-level kernel checks. No values here are trusted by the proof."""

from itertools import combinations_with_replacement

import tbase as t

dest = t.p / "formal" / "SpherePacking7"


def samples():
    for s in range(3):
        for r, (i, j, k) in enumerate(
            combinations_with_replacement(range(len(t.spans(s))), 3)
        ):
            yield s, r, i, j, k


def cost(s, i, j, k):
    # safe coefficient budget in bits, checked again by start
    ds = [t.span(t.spans(s)[i])[2] for i in (i, j, k)]
    return (318 + sum(d.bit_length() for d in ds) * t.deg[s] + 31) // 32 * 32 - 1


def generate():
    out = []
    for c, (s, r, i, j, k) in enumerate(samples()):
        group = c // 8
        if c % 8 == 0:
            dep = "TripleSeed" if group < 4 else f"TWords{group - 4:02d}"
            out = [
                f"""module

public import SpherePacking7.{dep}

/-! Generated upper nets for eight root boxes. Every word is checked by the kernel. -/

@[expose] public section

namespace SpherePacking7.TCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

"""
            ]
        idx, box, m, g = t.top(s, r)
        assert idx == [u if s == 0 else 7 * u for u in (i, j, k)]
        w = cost(s, i, j, k)
        id = f"{s}{i}{j}{k}"
        out.append(f"""def m{id} : ℕ := {hex(m)}
def g{id} : ℕ := {hex(g)}

theorem seed{id} : start {s} {i} {j} {k} {w} m{id} g{id} := by decide +kernel

""")
        if c % 8 == 7:
            out.append("end SpherePacking7.TCheck\n")
            f = dest / f"TWords{group:02d}.lean"
            f.write_text("".join(out), encoding="utf8", newline="\n")
            print(f.stem, f.stat().st_size, flush=True)


if __name__ == "__main__":
    generate()
