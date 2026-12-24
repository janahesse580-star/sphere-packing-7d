# Sources, scope and historical comparison

**Search cutoff for this version** — 24 December 2026 UTC.

## A fixed, reproducible comparison

The [dimension-seven report at revision e06b31f](https://github.com/ramuza0113-sketch/sphere-packing-3pt-lean4/blob/e06b31f7faaa505a462cd2e7be38a2f3ebfdb0b8/voronoi_exterior_4_to_7_report.json) gives the rational upper endpoint used for comparison. See also Hashimoto's [paper](https://doi.org/10.5281/zenodo.25251616) and [software](https://doi.org/10.5281/zenodo.25259526). [Henry Cohn's bounds table](https://cohn.mit.edu/sphere-packing/) displayed 0.3185122199272240 when checked for this release.

$$
\frac{15925610996361199181}{50000000000000000000}
 - \frac{63274791}{200000000}
 = \frac{106913246361199181}{50000000000000000000}
 = 0.00213826492722398362.
$$

The comparison is to Hashimoto v1.0.4. We did not identify a stronger verified general upper bound in the public material examined. This does not establish priority. A later bound would leave the displayed subtraction and the statement of this preprint unchanged.

## What is used

- Kevin Li's [truncated Voronoi work and certificates](https://github.com/Felpix-Studios/sphere-packing/tree/7c17998e895690854512d486e44a824a00c4ee59/preprints/D5-D7) combine flag estimates, cap inclusion–exclusion and positive kernels. The relevant earlier statements are identified in the paper's bibliography.
- Alexey Kravatskiy's [Delaunay hinge notes](https://github.com/alexlegeartis/SpherePackings/tree/46bd543f0408f61d613f1ddb76ca729c1910b1ad/research/delaunay-hinge-5-7-20261130) and [sliced-flag estimates](https://github.com/alexlegeartis/SpherePackings/tree/74ae0a7953d4a7995205fe51b68d6be64c76a878/research/d7-sliced-flag-exterior-20261214) inform the treatment of the end of a flag.
- Katsutoshi Hashimoto's [v1.0.4 paper](https://zenodo.org/records/25251616), in particular Section 7.1, supplies the coupled circumradius estimate and tangential quadrilateral argument. The numerical comparison is separate from their use.
- The harmonic and Fourier principles draw on [Bachoc–Vallentin](https://arxiv.org/abs/math/0608426) and [Cohn–Elkies](https://arxiv.org/abs/math/0110009). See [Cohn–de Laat–Salmon](https://arxiv.org/abs/2206.15373) for the general three-point approach.

The project develops a weighted inequality retaining edge and vertex radii, the exterior estimate at squared radius $81/50$, and bounds for triple intersections including a separate long-edge loss. It combines nested and localized projected kernels with finite neighbour counts, a triangle transfer and a global Fourier term. The concrete coefficients and their continuous-domain checks are part of the contribution. The lower construction is classical.

## How the comparison was checked

We checked the bounds table, recent arXiv records and updates, the cited authors' public project material, GitHub commit histories, tags, releases, issue and pull-request listings, Zenodo records and metadata indexes including DataCite and Crossref. The search included unpublished code and archive updates. Among the terms were “sphere packing”, “seven-dimensional”, “dimension 7”, “E7”, “Voronoi”, “orthoscheme”, “upper bounds”, the decimal 0.316373955 and shorter numerical prefixes. Results for fixed lattices, restricted families, finite clusters and kissing numbers were distinguished from upper bounds for arbitrary packings.

For an example of a relevant correction see [the author's revision on Zenodo](https://zenodo.org/records/24153133). A single-cell lower bound of 16 would not be justified by that argument. This paper sums over all cells before drawing a density conclusion.

Some searches were rate-limited or timed out and direct access to [a preprint version](https://www.preprints.org/manuscript/202606.1534/v9) was denied. The corresponding public revision record was checked separately. Search results are affected by indexing delays, query limits and changing repository contents. No claim is made about inaccessible or unpublished private work. No endorsement or review by the listed authors is implied.
