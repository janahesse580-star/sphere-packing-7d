"""Generate the integer polynomials and dyadic sign certificates checked in Lean."""

from pathlib import Path

from xpoly import F, off, test, x

base = Path(__file__).resolve().parents[2]
dest = base / "formal" / "SpherePacking7"


def low(p):
    z = 0
    for a in reversed(p.coeffs()):
        z = a + min(0, z)
    return z


def cover(p, a=F(0), b=F(483)):
    if low(p(a + (b - a) * x)) >= 0:
        return None
    m = (a + b) / 2
    return (cover(p, a, m), cover(p, m, b))


def tree(t):
    return ".leaf" if t is None else "(.fork " + tree(t[0]) + " " + tree(t[1]) + ")"


def split(t, p, i):
    lines = []

    def walk(t, a, d, name):
        if tree(t).count(".leaf") <= 4:
            term = "by decide +kernel"
        else:
            l = walk(t[0], 2 * a, d * 2, name + "l")
            r = walk(t[1], 2 * a + 483, d * 2, name + "r")
            term = f"by\n  rw [pass,Bool.and_eq_true]\n  exact ⟨{l},{r}⟩"
        lines.append(f"theorem {name} : pass ({p}) ({tree(t)}) {a} {d} := {term}\n")
        return name

    walk(t, 0, 1, "interval" + str(i))
    return "".join(lines)


def write(sub, text, dep="XGuard"):
    header = f"""module

public import SpherePacking7.{dep}

/-! Generated exterior-volume certificates. The Lean kernel checks all the bounds. -/

@[expose] public section

namespace SpherePacking7.Exterior

open IntPoly

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
    (dest / (sub + ".lean")).write_text(
        header + text + "\nend SpherePacking7.Exterior\n", encoding="utf8", newline="\n"
    )


def generate():
    P = test(72)
    v = P[6]
    s = (
        "def p6 : Poly := ⟨[\n  "
        + ",\n  ".join(str(t) for t in v.numer().coeffs())
        + "],\n  "
        + str(v.denom())
        + "⟩\n\n"
    )
    for i in reversed(range(6)):
        s += f"def p{i} := p{i + 1}.lower {7 - i} ({off[i]})\n"
    s += "\n"
    for i in range(7):
        s += f"theorem den{i} : 0 < p{i}.den := by decide +kernel\n"
    for i in range(1, 6):
        s += f"theorem atZero{i} : p{i}.eval 0 = 0 := by\n  have h : p{i}.coeff.headD 0 = 0 := by decide +kernel\n  exact eval_zero h\n"
    s += "\n"
    for i, f in enumerate(
        [1 - P[0]]
        + [P[i].derivative() for i in range(1, 6)]
        + [v.derivative().derivative()]
    ):
        t = cover(f)
        p = (
            "residual p0"
            if i == 0
            else "grad (grad p6.coeff)"
            if i == 6
            else f"grad p{i}.coeff"
        )
        s += f"def tree{i} : Cover := {tree(t)}\n"
        print(i, tree(t).count(".leaf"))
        s += split(t, p, i)
        s += f"theorem sign{i} : verify ({p}) tree{i} := interval{i}\n\n"
    write("XData", s)


if __name__ == "__main__":
    generate()
