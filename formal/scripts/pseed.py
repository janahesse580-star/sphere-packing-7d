"""Kernel certificates for both nets, with the appropriate local polynomial on each interval."""

from fractions import Fraction

from pgen import dest, end, head, names, read, span


def tag(code):
    a, b = map(Fraction, read(code)["box"][2])
    j = 0
    for c in (
        Fraction(-3, 5),
        Fraction(-2, 5),
        Fraction(-1, 10),
        Fraction(-1, 25),
        Fraction(0),
        Fraction(1, 20),
        Fraction(1, 2),
    ):
        if a >= c:
            j += 1
        elif code[1] == "0" or c == Fraction(1, 2):
            assert b <= c
    return j if code[1] == "0" or j == 7 else 0


def budget(code):
    d = read(code)
    return (
        416 + sum(span(t)[2].bit_length() * n for t, n in zip(d["box"], d["degs"])) + 31
    ) // 32 * 32 - 1


def item(code):
    s, r, k, _ = code
    return f"""
theorem seed{code} : seed {s} {r} {k} {tag(code)} dim{code} {budget(code)} init{code} :=
  by decide +kernel
"""


def generate():
    for g in range((len(names) + 9) // 10):
        deps = ["PSeed", f"PWords{g:02d}"]
        if g >= 4:
            deps.append(f"PStart{g - 4:02d}")
        text = (
            head(deps, "Checks of the two initial nets by exact reduction.")
            + "".join(item(c) for c in names[10 * g : 10 * g + 10])
            + end
        )
        (dest / f"PStart{g:02d}.lean").write_text(text, encoding="utf8", newline="\n")
    print(len(names), min(map(budget, names)), max(map(budget, names)))


if __name__ == "__main__":
    generate()
