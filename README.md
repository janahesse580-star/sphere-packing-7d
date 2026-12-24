# A computer-assisted upper bound for sphere packing in seven dimensions

**janahesse580 · v2.0.0 · 24 December 2026**

[Read the paper (PDF)](paper/sphere-packing-7d.pdf) · [Lean theorems](formal/SpherePacking7/Main.lean) · [中文说明](docs/zh.md) · [LaTeX source](paper/main.tex) · [Proof map](docs/proof-map.md) · [Verification report](docs/verification.md) · [Prior work](docs/prior-art.md)

For congruent balls in Euclidean seven-space the result of this preprint is

$$
\frac{\pi^3}{105}\ \le\ \Delta_7\ \le\ \frac{63274791}{200000000}=0.316373955.
$$

Here $\Delta_7$ is the supremum of upper covered-volume densities. The upper bound applies to **every packing**, including nonlattice and nonperiodic ones. The lower bound is the classical $E_7$ construction. The exact optimum remains open.

**Status.** This computer-assisted preprint includes an end-to-end Lean 4 proof of the two bounds, exact certificate data and two Python verification paths. It has not received external peer review. The [first release](https://github.com/janahesse580-star/sphere-packing-7d/releases/tag/v1.0.0) preserves the earlier paper and computations. Version 2 adds the formal proof and the corresponding mathematical arguments in §9 of the article. The rational upper endpoint is unchanged.

## Verify the theorem in Lean

With Lean 4.37.1 and Lake (or elan), Git and Python 3.12, start at the root of a clean checkout and run

```sh
python -I -B formal/check.py --cache --threads 3 --logs results/lean
```

The script uses the locked Mathlib revision. It builds the project from source with `lake build`, runs `lake env lean Audit.lean` and checks 927 axiom reports. The axiom set for both results is `propext`, `Classical.choice` and `Quot.sound`. See the [build guide](formal/README.md) for the individual commands and the optional reconstruction of 113 generated source files.

| Declaration in `SpherePacking7` | Statement |
| --- | --- |
| [`packing_upper`](formal/SpherePacking7/Main.lean#L25) | For every set of centres in seven-dimensional Euclidean space, pairwise separation by at least two implies the stated bound on the upper density. |
| [`density_bounds`](formal/SpherePacking7/Main.lean#L35) | The two inequalities for the supremum, with no hypotheses. |

Read the [definitions](formal/SpherePacking7/Basic.lean#L17) and the [expanded statements](formal/Audit.lean#L941) to check the scope. The [proof map](docs/proof-map.md) connects article sections and code. The [audit index](formal/INDEX.md) links each selected declaration to its source. The Lean proof checks all its own certificates. It does not import results from the Python programs.

## Reproduce the numerical certificates

From the root of a full checkout or extracted source archive, use CPython 3.12 with `venv` and `pip`.

```sh
python -I -B reproduce.py
```

The command checks [SHA256SUMS](SHA256SUMS), creates a temporary environment, installs a hash-pinned python-flint 0.9.0 wheel and runs ten checks. It needs access to PyPI and a supported wheel for the second path. No numerical optimizer, external data or private account is needed. The default is three concurrent jobs. Allow several minutes.

| Other modes | Command |
| --- | --- |
| Primary proof checks, offline, standard library only | `python -I -B reproduce.py --stdlib` |
| Both paths in an existing Python 3.12 environment with python-flint 0.9.0 | `python -I -B reproduce.py --installed` |
| Save each check's output and limit concurrency | `python -I -B reproduce.py --logs results --jobs 2` |
| Check file integrity only | `python -I -B reproduce.py --check-only` |

The primary Python traversal has 128 triple roots and 71 pair roots, with 102,865 nodes in total. Look for `ALL_TRAVERSALS_PASS`, then `CERTIFICATE_PASS` and exit status zero. Do not disable assertions. See [verification and expected output](docs/verification.md) before interpreting a run.

## What the proof uses

1. Reduce to saturated packings with cubic periods. Estimate the volume outside the cutoff $R^2=81/50$ by averaging over Voronoi flags.
2. Bound the removed caps inside the cutoff by third-order inclusion–exclusion. Use positive kernels on directions, including projections perpendicular to a chosen direction, and cancel signed terms around triangles.
3. Apply Poisson summation to a radial Schwartz function. The resulting quadratic in the centre density rules out densities at or above the stated rational threshold for the saturated periodic problem. A finite-window estimate gives the asserted upper bound for arbitrary packings.

The [exact parameter file](cert/coeff.json) is the frozen R140 input. Its SHA-256 is `f8269455327c54f80f914bdf265f6a18c3e0342df1b7020ef98971beb92e23b8`. A numerical run used to find candidates reported `NumericalError`. All decisive inequalities are checked afresh from the rational input.

Relative to [Hashimoto's v1.0.4 entry](https://github.com/ramuza0113-sketch/sphere-packing-3pt-lean4/blob/e06b31f7faaa505a462cd2e7be38a2f3ebfdb0b8/voronoi_exterior_4_to_7_report.json), the exact decrease is $106913246361199181/50000000000000000000$. This is a fixed comparison. The [literature note](docs/prior-art.md) describes earlier contributions and limits on the search.

## Rebuild the article

```sh
cd paper
tectonic -X compile main.tex
```

This writes `main.pdf`. The distributed copy is called `sphere-packing-7d.pdf`. The first run may download TeX packages. Recompilation can change PDF metadata or font objects. The distributed PDF is covered by the manifest.

## Attribution and reuse

janahesse580 is the project initiator and specified the problem and release scope. OpenAI's AI assistant carried out the mathematical development, numerical search, implementation, internal verification, writing and Lean formalization. All verification paths were developed within the same project. See [CITATION.cff](CITATION.cff) and [licensing by file](LICENSE.md). Original text and certificates are under CC BY 4.0. Original code, including the Lean development, is under MIT.
