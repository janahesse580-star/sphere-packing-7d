import ast
from fractions import Fraction as F
from math import factorial, lcm
from pathlib import Path

root = Path(__file__).resolve().parents[2]
target = root / "formal" / "SpherePacking7"


def put(f, s):
    (target / (f + ".lean")).write_text(s, encoding="utf8", newline="\n")


def mul(a, b):
    if not a or not b:
        return []
    x = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            x[i + j] += v * w
    return x


def sc(c, p):
    return [c * x for x in p]


def add(*ps):
    return [sum(a[i] for a in ps if i < len(a)) for i in range(max(map(len, ps)))]


def denom(ps):
    return lcm(*(F(x).denominator for p in ps for x in p))


def intpoly(p, d):
    q = sc(d, p)
    assert all(x == int(x) for x in q)
    return list(map(int, q))


def module(imp, doc):
    return (
        "module\n\n"
        + "".join("public import SpherePacking7." + a + "\n" for a in imp)
        + "\n/-! "
        + doc
        + " -/\n\n@[expose] public noncomputable section\n\nopen Set Metric MeasureTheory Filter Topology\nopen scoped Classical RealInnerProductSpace\n\nnamespace SpherePacking7.R140\n\nopen Harmonic Schur IntPoly\n\nset_option maxRecDepth 8000\nset_option maxHeartbeats 8000000\n\n"
    )


edges = [2000, 2005, 2140, 2355, 2546]
off = [0, 4, 8, 11, 14]
ps = []
for i in range(4):
    a, b = edges[i : i + 2]
    t = [F(-a - b, b - a), F(2000, b - a)]
    t2 = mul(t, t)
    ps.extend([[1], t, sc(F(1, 2), add(sc(3, t2), [-1]))])
    if i < 2:
        ps.append(sc(F(1, 2), add(sc(5, mul(t, t2)), sc(-3, t))))
dp = denom(ps)
pint = [intpoly(p, dp) for p in ps]


def mvec(a):
    return "![" + ",\n    ".join(str(s) for s in a) + "]"


s = module(
    ["LocalEnergy", "PolyAlgebra"],
    "Integer coordinates for the 14 radial basis functions. Equality is checked against the harmonic recurrence on every shell.",
)
s += (
    "def phiDen : ℤ := "
    + str(dp)
    + "\n\ndef rawPhi : Fin 14 → Coeff :=\n  "
    + mvec(pint)
    + "\n\n"
)
s += """def phiZ (s : Shell) (i : Fin 14) : Coeff :=
  if off s ≤ i.val ∧ i.val < off s + len s then rawPhi i else []

theorem value_phiZ (s : Shell) (i : Fin 14) (x : ℝ) :
    value (phiZ s i) x = (phiDen:ℝ) * phiAt s x i := by
  fin_cases s <;> fin_cases i <;>
    norm_num [phiZ,phiDen,rawPhi,phiAt,off,len,node,lo,hi,E₀,E₁,E₂,E₃,E₄,
      P,gegen,Harmonic.c,Harmonic.d,value] <;> ring

end SpherePacking7.R140
"""
put("RadialBasis", s)


def mat(name):
    k = "def " + name + " : ZMat"
    for f in sorted(target.glob("R140*.lean")):
        raw = f.read_text("utf8")
        if k in raw:
            v = raw.split(k)[1].split(":=", 1)[1].split("]]")[0].strip() + "]]"
            return ast.literal_eval(v.replace("!", ""))
    raise KeyError(name)


As = [mat("A" + str(i)) for i in range(15)]
Bs = [mat("B" + str(i) + "_0") for i in range(3)]
M0 = mat("M0")


def diag(i, j):
    return As[0][i + 1][j + 1] + sum(A[i][j] for A in As[1:])


def charge(s):
    I = range(*off[s : s + 2])
    lin = add(*(sc(As[0][0][i + 1], pint[i]) for i in I))
    quad = add(*(sc(diag(i, j), mul(pint[i], pint[j])) for i in I for j in I))
    const = M0[0][0] * (s == 0) + sum(sum(map(sum, B)) for B in Bs[s:])
    return add(sc(6 * dp, lin), sc(3, quad), [const * dp**2])


dc = 6 * 10**17 * dp**2
q = F(81, 50)
ph = F(3141592653589793239, 10**18)
rh = F(1272792206135785544, 10**18)
sraw = [
    F(16, 35) * q**3 * rh,
    -(q**3) / 2,
    0,
    q**2 / 8,
    0,
    -F(3, 5) * q / 32,
    0,
    F(1, 7 * 128),
]
sz = sc(ph**3 / 6, sraw)
ds = denom([sz])
sz = intpoly(sz, ds)
dt = factorial(70) * 4**71
tay = [
    a
    for i in range(71)
    for a in (7**i * 4 ** (71 - i) * (factorial(70) // factorial(i)), 0)
]
lag = (target / "LagData.lean").read_text(encoding="utf8")
pc = ast.literal_eval(lag.split("def plain : Coeff := ")[1].splitlines()[0])
dl = int(lag.split("def denL : ℤ := ")[1].splitlines()[0])
dr = dl * 10**16 * 4 ** len(pc)
pr = [a for i, p in enumerate(pc) for a in (p * 7**i * 4 ** (len(pc) - i), 0)]
dd = dc * ds


def dpart(s):
    return add(sc(dc, sz), sc(ds, charge(s)))


def poly(s):
    return add(
        sc(-dr * 10**24, mul(dpart(s), tay)), sc(-dd * dt * 10**24, pr), [-dd * dt * dr]
    )


def affine(p, a, b, d):
    q = []
    D = 1
    for c in p[::-1]:
        D *= d
        q = add([c * D], sc(a, q), [0] + sc(b, q))
    return q


def low(p):
    r = 0
    for c in p[::-1]:
        r = c + min(0, r)
    return r


def strips(p, s):
    a, b = edges[s : s + 2]
    initial = affine(p, a, b - a, 1000)

    def shift(p, l, w):
        if low(p) > 0:
            return [w]
        assert w > 1, (a, l)
        return shift(affine(p, 0, 1, 2), l, w // 2) + shift(
            affine(p, 1, 1, 2), l + w // 2, w // 2
        )

    return shift(initial, 0, 1024)


for i in range(4):
    h = affine(dpart(i), edges[i], edges[i + 1] - edges[i], 1000)
    print(
        i,
        low(h) / 1000 ** len(dpart(i)) / dd,
        -low(sc(-1, h)) / 1000 ** len(dpart(i)) / dd,
        strips(poly(i), i),
    )

s = module(
    ["ChargePoly", "SingleCap", "Taylor"],
    "The first certificate reduction. All four numerator rows are checked against the matrix contractions. The extension is bounded with outward rounding at the two irrational constants.",
)
s += "open Slice Spectral Real Comparison\n\n"
s += "def sDen : ℤ := " + str(ds) + "\ndef sZ : Coeff := " + str(sz) + "\n"
s += "def dIndex : Shell → Coeff :=\n  " + mvec([dpart(i) for i in range(4)]) + "\n"
s += """
def rUp : ℝ := 1272792206135785544/10^18

def sUp (x : ℝ) := piHi^3/6 *
  (16/35 * Q^3 * rUp - Q^3*(x/2) + Q^2*(x/2)^3 - 3/5*Q*(x/2)^5 + (x/2)^7/7)

theorem rUp_ge : R ≤ rUp := by
  apply (sq_le_sq₀ R_pos.le (by norm_num [rUp])).mp
  rw [R_sq]
  norm_num [Q,rUp]

theorem sUp_ge {x : ℝ} (hx : 0 ≤ x) : sPlus x ≤ sUp x := by
  have h := pi_bounds.2
  apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ pi_nonneg h 3)
    (by norm_num)) _ (sRaw_nonneg (by positivity)) (by unfold piHi; positivity)
  rw [sRaw,show R^7 = Q^3*R by rw [← R_sq];ring]
  have := Q_pos
  linarith [mul_le_mul_of_nonneg_left rUp_ge (show 0 ≤ Q^3 by positivity)]

theorem value_sZ (x : ℝ) : value sZ x = (sDen:ℝ) * sUp x := by
  norm_num [value,sZ,sDen,sUp,piHi,rUp,Q]
  ring

def dDen : ℤ := chargeDen*sDen

def dUpper (x : ℝ) := sUp x + chargeD x

theorem dDen_pos : 0 < dDen := by decide +kernel

theorem dIndex_eq (s : Shell) :
    dIndex s = IntPoly.add (IntPoly.scale chargeDen sZ) (IntPoly.scale sDen (chargeZ s)) := by
  fin_cases s <;> decide +kernel

theorem value_dIndex (x : ℝ) :
    value (dIndex (shell x)) x = (dDen:ℝ) * dUpper x := by
  rw [dIndex_eq,value_add,value_scale,value_scale,value_sZ,value_chargeZ,dDen,Int.cast_mul,dUpper]
  ring

def expDen : ℤ := 4^(tay 70).length * (Nat.factorial 70:ℤ)
def radDen : ℤ := 4^plain.length * (denC*denL)

def residual (s : Shell) : Coeff :=
  IntPoly.add (IntPoly.scale (-radDen*10^24) (mul (dIndex s) (subSq 7 4 (tay 70))))
    (IntPoly.add (IntPoly.scale (-dDen*expDen*10^24) (subSq 7 4 plain)) [-dDen*expDen*radDen])

end SpherePacking7.R140
"""
put("DData", s)


def greedy(s):
    base = affine(poly(s), edges[s], edges[s + 1] - edges[s], 1000)
    # Diagonal powers in the substitution let us compute a split at each left
    # endpoint once, then vary the width exactly by positive scaling.
    L = 0
    bound = 1024
    out = []
    while L < bound:
        w = affine(base, L, 1, bound)
        l, h = 0, bound - L + 1
        while h > l + 1:
            g = (l + h) // 2
            z = 0
            for c in w[::-1]:
                z = c + g * min(z, 0)
            if z > 0:
                l = g
            else:
                h = g
        assert l > 0
        out.append(l)
        L += l
    from math import gcd

    fac = edges[s + 1] - edges[s]
    k = gcd(bound * 1000, edges[s] * bound, *(fac * l for l in out))
    return (
        1000 * bound // k,
        edges[s] * bound // k,
        edges[s + 1] * bound // k,
        [l * fac // k for l in out],
    )


for i in range(4):
    den, lb, ub, ws = greedy(i)
    h = module(
        ["DData"],
        "Consecutive rational strips on closed shell "
        + str(i)
        + ". Each positive sign is decided by kernel reduction.",
    )
    h = h.replace("8000000", "32000000").replace(
        "maxRecDepth 8000", "maxRecDepth 16000"
    )
    a = lb
    tags = []
    for j in range(0, len(ws), 2):
        W = ws[j : j + 2]
        b = a + sum(W)
        tag = f"part{i}_{j // 2}"
        tags.append(tag)
        h += f"private theorem {tag} : Good (residual {i}) {den} {a} {b} :=\n  verify (by decide) {W} (by decide +kernel)\n\n"
        a = b
    assert ub == a

    def glue(t):
        if len(t) == 1:
            return t[0]
        j = len(t) // 2
        return "(join " + glue(t[:j]) + " " + glue(t[j:]) + ")"

    h += f"""theorem certD{i} (x : ℝ) (hl : lo {i} ≤ x) (hu : x ≤ hi {i}) :
    0 < value (residual {i}) x := by
  have h := {glue(tags)}
  norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
  exact h x (by push_cast; linarith) (by push_cast; linarith)

end SpherePacking7.R140
"""
    put("DCert" + str(i), h)
