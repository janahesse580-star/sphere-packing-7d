# Verification report for v2.0.0

[Theorem and proof map](proof-map.md) · [Lean build guide](../formal/README.md) · [Article](../paper/sphere-packing-7d.pdf)

## Reproduce the Python checks from a clean copy

Download the complete release source, extract it, and work in the directory containing `reproduce.py`. Use CPython 3.12, with assertions enabled.

```sh
python -I -B reproduce.py --logs results
```

An ordinary successful run exits with status 0, prints ten `PASS` lines for the programs below, and ends with the lines

```text
CERTIFICATE_PASS  pi^3/105 <= Delta_7 <= 63274791/200000000 = 0.316373955
Historical difference = 106913246361199181/50000000000000000000
```

The order of completion can vary. The primary arithmetic uses the standard library in isolated child interpreters with site packages disabled. For that path alone, use `python -I -B reproduce.py --stdlib --logs results`. Its six programs include an ordered-index consistency test. For the complete run, `requirements.lock` pins supported CPython 3.12 wheels of python-flint 0.9.0 by SHA-256. With an existing installation of that version use `--installed`. The default launcher makes a temporary virtual environment and removes it on exit. `--jobs 1` reduces peak resource use. A failed checksum means the copied files changed. Restore the original bytes, including line endings, before interpreting any result.

## What was checked

| Program | Expected observation |
| --- | --- |
| `checks/geometry.py` | Eight words, determinant magnitude 16, the stated Gram matrix and area-lemma constants. |
| `checks/tail.py` | Total outer loss below $4.005\times 10^{-10}$. |
| `checks/counts.py` | Exact direction bounds 144, 220 and 414. |
| `checks/exterior.py` | The lower estimate exceeds $2805474856/10^{13}$. The node values and remainder reproduce the data in `cert/exterior.json`. |
| `checks/kernel.py` | Coefficients, signs, matrix tests, 64 triangle identities, all three types of inequalities, strict margin greater than $811/10^{12}$. |
| `audit/ordered.py` | Exact examples compare ordered and grouped localized sums, including antipodes. |
| `audit/independent.py` | Leading minors, Sturm counts, Taylor tests, root enclosure, independent pair and triple counts. |
| `audit/cubic.py` | Alternative bound for triple integrals, 73,716 nodes. |
| `audit/reverse.py` | Second integration order for the exterior estimate. |
| `audit/rodrigues.py` | An independent expansion of the direction-count polynomials. |

The primary one-variable runs have 35 and 57 leaves for the two half-lines and 3, 4, 2, 4 for the four singletons. The alternative singleton test has 17, 16, 10, 15 leaves. The main multivariate runs give the following counts.

| Family | Roots | All nodes | Leaves | Maximum depth |
| --- | ---: | ---: | ---: | ---: |
| Triple, shell 0 | 120 | 58,176 | 29,148 | 44 |
| Triple, shell 1 | 4 | 12,940 | 6,472 | 39 |
| Triple, shell 2 | 4 | 1,474 | 739 | 32 |
| Pair | 71 | 30,275 | 15,173 | 29 |
| Total | 199 | 102,865 | 51,532 | 44 |

The driver checks each root's node count, maximum depth and traversal digest against `cert/coverage.json`. Those digests identify the computation. Sign decisions come from the exact or enclosing arithmetic described in the paper. The second implementation rebuilt 72,590 triple and 30,275 pair nodes. The lower rational test margin is about $8.1190148053\times10^{-10}$. The independent Arb enclosure gives a positive quadratic root times unit-ball volume within $10^{-34}$ of $0.31637395474381175925003587980800536$. The quoted theorem uses the rational upper endpoint $63274791/200000000$.

## Provenance of the release

The development input R140 and its replay package R146 were frozen before preparation of this release. The following hashes identify that replay and the public input.

| Item | SHA-256 |
| --- | --- |
| R140 archive | `c328ce97624fa84a9874856d0cf51a543d466d6fda530e4a5232ce8689fb7f2d` |
| R146 archive | `c67082dd0967903ed34779622cd1b9d74ae4e8df93bf7dd8cc8ce9f9fab81c20` |
| `cert/coeff.json`, 188,860 bytes | `f8269455327c54f80f914bdf265f6a18c3e0342df1b7020ef98971beb92e23b8` |

On 24 December 2026, the original isolated replay ran under CPython 3.12.16 on Windows x86-64 with python-flint 0.9.0 and assertions enabled. Nine principal checks and four separate checks on limitations of other methods passed in 310.09 seconds with `R146_CLEAN_PASS`. The separate ordered-index and contents checks took 10.97 and 0.20 seconds. All three processes exited with status 0. Times are descriptive only. The limitations do not enter the density proof.

For distribution we removed dependencies on historical input archives and made the auxiliary imports explicit. An initial packaging test caught a missing `comb` import in the alternate transformation routine. The corrected package was rerun, including both implementations and comparison of all 199 traversal records with the frozen run. The exact coefficient file is unchanged. No numerical solver log is needed. Probe9 reported `NumericalError` during the original exploratory search.

## End-to-end verification in Lean

From the root of a clean copy with Git, Lake, the locked Lean 4.37.1 toolchain and Python 3.12 available, run

```sh
python -I -B formal/check.py --cache --threads 3 --logs results/lean
```

The project imports Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The wrapper checks the actual revisions of all nine dependency repositories. The library root imports [Main](../formal/SpherePacking7/Main.lean). Its import graph reaches 315 local proof modules. In a clean build the project uses its own sources and only the external dependencies can come from upstream caches. [Audit.lean](../formal/Audit.lean) is run separately. Look for the definitions, both final theorem types, a zero exit status and `AUDIT_PASS 927 declarations`. The exact expected output for the two theorems is in the [build guide](../formal/README.md). The audit rejects a missing or duplicate axiom entry and any dependency outside the three standard Lean axioms listed there.

The Lean proof covers the original upper-density definition for arbitrary sets of centres, the explicit lower construction and the full upper bound. It proves the continuous-domain tests from the actual data. The proof does not require that every individual computation in the earlier Python path be translated literally. Section 9 replaces the exterior quadrature with polynomial integration, proves positivity by a Gram recursion and uses affine supports in the double-cap estimates. The subdivision counts for these comparisons are therefore different.

| Lean family | Roots | Nodes | Leaves | Maximum depth |
| --- | ---: | ---: | ---: | ---: |
| Triple, shell 0 | 120 | 58,744 | 29,432 | 47 |
| Triple, shell 1 | 4 | 13,496 | 6,750 | 42 |
| Triple, shell 2 | 4 | 1,476 | 740 | 32 |
| Pair | 71 | 28,349 | 14,210 | 29 |
| Total | 199 | 102,065 | 51,132 | 47 |

Each binary forest satisfies `nodes = 2 * leaves - roots`. The formal proof verifies each branch and the union of its two closed children. The counts are descriptive. A reconstruction in a separate directory checks the literal triangle data, scalars and all 113 generated Lean files against the distribution. Use `formal/regenerate.py` as described in the build guide. The release workflow runs the original computations, the generator comparison and the formal build in separate jobs.

All checks were developed within this project. The article has not received external peer review. The auxiliary method-limitation results R141 and R144 are outside the scope of this formalization.
