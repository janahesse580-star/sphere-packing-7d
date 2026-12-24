# Seven-dimensional sphere packing in Lean 4

[Main theorems](SpherePacking7/Main.lean) · [Definitions](SpherePacking7/Basic.lean) · [Proof map](../docs/proof-map.md) · [Audit](Audit.lean) · [Declaration index](INDEX.md) · [Import list](imports.tsv)

The goal is an inequality for all separated sets of centres in Euclidean seven-space. In the namespace `SpherePacking7`, the two main declarations have the following types.

```lean
theorem packing_upper {X : Set Space} (hX : IsPacking X) :
    upperDensity X ≤ (63274791 : ℝ) / 200000000

theorem density_bounds :
    Real.pi ^ 3 / 105 ≤ delta7 ∧ delta7 ≤ (63274791 : ℝ) / 200000000
```

`Space` is `EuclideanSpace ℝ (Fin 7)`. For distinct elements of `X` the only condition in `IsPacking` is distance at least two. The convention for a unit ball is open. The fraction of a ball of radius $L$ about the origin covered by the union of the unit balls is computed with Lebesgue volume. The filter is `atTop` in the real variable $L$. The definition of `delta7` takes the supremum of all such upper limits. The last two [checks in Audit.lean](Audit.lean#L941) apply the theorems to these types written out entirely with Mathlib definitions. In particular, the second statement has no hypothesis, implicit packing parameter or external certificate argument.

## Build and audit

Start from a new copy of the full source distribution. Use Git, [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with Lake, and Python 3.12. With [elan](https://github.com/leanprover/elan), the [toolchain file](lean-toolchain) selects Lean when Lake runs in this directory. The [manifest](lake-manifest.json) fixes Mathlib at [58f6e1abecd1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and pins the transitive dependencies. Keep the manifest unchanged.

From the **repository root**, run

```sh
python -I -B formal/check.py --cache --threads 3 --logs results/lean
```

The wrapper uses only the Python standard library. It verifies that the library imports every local proof module, checks for unwanted source tokens, fetches the Mathlib cache for the imported modules, checks the Lean version and the actual Git revisions of all nine dependencies, runs `lake build` and runs `lake env lean Audit.lean`. It then checks the complete list of axiom requests against the output. The network is needed for the toolchain, dependency checkouts and upstream cache. All 315 project modules and the library root are built from the included Lean sources in a clean checkout. The independent audit file is elaborated afterwards.

Allow substantial time for the kernel computations and several gigabytes for the toolchain and Mathlib. To reduce peak memory, set `--threads 1`. Large exact integer computations in `TWords`, `TWork`, `PStart` and `XData` can run for minutes without printing progress. Without `--cache` the build uses existing dependencies or compiles any missing ones. No search program, Python package or JSON input is invoked by the Lean sources.

To run the individual Lean commands directly, from the repository root use

```sh
cd formal
lake exe cache get
lake build
lake env lean Audit.lean
```

The unqualified cache command can fetch more of Mathlib than the wrapper. The wrapper additionally checks the audit output and saves the dependency, version, build and audit logs. The expected summary includes

```text
IMPORTS_PASS 315 local modules plus the library root
DEPENDENCIES_PASS 9 pinned checkouts
AUDIT_PASS 927 declarations ['Classical.choice', 'Quot.sound', 'propext']
```

The two main lines in the audit report are

```text
'SpherePacking7.packing_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpherePacking7.density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The list is transitive. Each selected declaration must report a subset of those three standard Lean axioms. No project axiom, unproved placeholder or native evaluation bridge is used. Finite tests are justified by propositions proved in Lean, including kernel reduction of closed computations. Source digests, source scans, Python checks, and the existence of an audit log cannot establish the theorem by themselves.

## Structure

| Part | Start reading at | Role |
| --- | --- | --- |
| Volume and density | [Basic](SpherePacking7/Basic.lean), [Observation](SpherePacking7/Observation.lean), [Density](SpherePacking7/Density.lean) | Local finiteness, countability, null boundaries, centre counts and the two limits. |
| Periodic reduction | [Period](SpherePacking7/Period.lean), [Saturation](SpherePacking7/Saturation.lean) | Extend by period orbits. Replicate finite windows with a gap of two. |
| Lower construction | [E7](SpherePacking7/E7.lean), [E7Basis](SpherePacking7/E7Basis.lean), [E7Fundamental](SpherePacking7/E7Fundamental.lean) | Eight binary words, the integral basis, minimum distance two, fundamental volume 16 and density. |
| Cells | [Voronoi](SpherePacking7/Voronoi.lean), [CellVolume](SpherePacking7/CellVolume.lean) | Almost everywhere disjoint cells with exact period volume. |
| Exterior fraction | [XData](SpherePacking7/XData.lean), [XStep](SpherePacking7/XStep.lean), [FanInduction](SpherePacking7/FanInduction.lean), [FanBalance](SpherePacking7/FanBalance.lean) | Polynomial lower bounds pass through conical integration to a two-dimensional estimate and back to every saturated cell. |
| Overlaps | [Caps](SpherePacking7/Caps.lean), [FineTriple](SpherePacking7/FineTriple.lean), [OuterTriple](SpherePacking7/OuterTriple.lean), [LensCorner](SpherePacking7/LensCorner.lean) | Bonferroni inequality, true Euclidean slices, the outer tail and affine supports for pair volumes. |
| Positive kernels | [GramLift](SpherePacking7/GramLift.lean), [Counts](SpherePacking7/Counts.lean), [Blocks](SpherePacking7/Blocks.lean), [LocalEnergy](SpherePacking7/LocalEnergy.lean) | Gram representations, direction bounds, exact elimination, augmentation, multiplicities and repeated indices. |
| Finite tests | [SingleBound](SpherePacking7/SingleBound.lean), [PairBound](SpherePacking7/PairBound.lean), [TripleBound](SpherePacking7/TripleBound.lean), [AllCaps](SpherePacking7/AllCaps.lean) | Bind the actual coefficients to the local inequalities. All admissible inputs are covered. |
| Averaging | [TriangleSum](SpherePacking7/TriangleSum.lean), [SpectralBound](SpherePacking7/SpectralBound.lean), [Assembly](SpherePacking7/Assembly.lean) | Periodic cancellation, Poisson identity, omitted terms and quadratic comparison. |
| Final inference | [Constants](SpherePacking7/Constants.lean), [Main](SpherePacking7/Main.lean) | A strict margin for the saturated periodic case, the unrestricted upper bound and the two-sided theorem. |

## Regenerate the certificate sources

This is a separate consistency test. In a temporary Python 3.12 environment, at the repository root, run

```sh
python -m pip install --only-binary=:all: --require-hashes -r requirements.lock
python -I -B formal/regenerate.py
python -I -B formal/index.py
```

The first script expands all 64 ordered triangle assignments, compares literal scalars with [the rational input](../cert/coeff.json), runs the [generators](scripts) in a separate directory and compares 113 generated files byte for byte. With `--output results/regenerated` it preserves the intermediate data in that new directory. The second script checks the navigation files. The expected markers are `LITERAL_DATA_PASS`, `REGENERATION_PASS 113 files` and `INDEX_PASS`.

A generated certificate proposes a proof for the kernel to check. For example, [NetSplit](SpherePacking7/NetSplit.lean) proves coverage by the two closed children of a subdivision. [PackedSplit](SpherePacking7/PackedSplit.lean) controls the rounding in the packed integer representation. [RootCheck](SpherePacking7/RootCheck.lean) links the coefficients to the upper nets. The pair and triple checkers prove what each terminal decision implies. The witnesses can therefore be generated outside Lean without trusting their generator.

The article's §9 explains differences from the earlier computational method. The regenerated subdivisions are the ones used in that section. The checks in §8 have their own node counts and enclosure rules. The two paths prove the same endpoint. See [verification details](../docs/verification.md).
