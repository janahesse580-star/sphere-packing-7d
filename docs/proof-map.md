# From the theorem to the checks

[Article](../paper/sphere-packing-7d.pdf) · [Verification report](verification.md) · [Literature and attribution](prior-art.md)

The paper numbers theorems, lemmas and propositions consecutively. The R numbers below are development milestones in the project. The entire argument and all inputs needed to reproduce it are in this distribution. No earlier working directory is required. **Lean status for v1.0.0 is “none” in every row.** No formal theorem identifier is assigned to any row in this release.

| Paper statement | Development and proof | Computational evidence | Lean |
| --- | --- | --- | --- |
| §1· Theorem 1 | R140 and R148. Combine Lemma 2, Proposition 3 and the periodic quadratic of §7. | Final rational test in [kernel](../checks/kernel.py), independent root in [independent](../audit/independent.py). | None |
| §2· Lemma 2 | Periodic integral, saturation, replication and grid bound. First send the observation radius to infinity, then the cube size. | Analytic proof in [periods](../paper/periods.tex). | None |
| §2· Proposition 3 | Classical $E_7$ via eight binary patterns. Identify a basis by its determinant and Gram matrix. | [geometry](../checks/geometry.py), `lattice`. | None |
| §2.1· Cell identity | R009c. Partition by nearest centres up to null bisectors, then translate the period-cube pieces. | [periods](../paper/periods.tex), analytic. | None |
| §3· Lemma 4 | R009c, foundational argument pp. 3–6. Circumradius constraints, face decomposition and weighted polygon area, including non-simple faces. | [flags](../paper/flags.tex) and [geometry](../checks/geometry.py), `flags` for endpoint arithmetic. | None |
| §4· Proposition 5 | R075. Transfer the area estimate to the exterior fraction using a five-dimensional simplex and a quadrature remainder. | [exterior](../checks/exterior.py), [node data](../cert/exterior.json), [reverse order](../audit/reverse.py). | None |
| §5.1· Two-cap lens | R009c and R140. Slice integration, derivatives and a lower enclosure on admissible boxes. | [Bernstein and interval routines](../checks/bernstein.py), [kernel](../checks/kernel.py), [peer](../audit/peer.py). | None |
| §5.2· Three-cap bound | R031, R036, R140. Centre transverse slices, integrate in two ways and round the upper bound outwards. | [series](../checks/series.py), [triple](../audit/triple.py), [triples](../audit/triples.py), [cubic](../audit/cubic.py). | None |
| §5.3· Outer loss | R073. Separate triples containing a long incident edge and bound their total by counting and a simplex estimate. | [tail](../checks/tail.py). | None |
| §6.1· Lemma 6 | R009c, R134. Finite-dimensional harmonic projection, homogenization and zero vectors. | [energies](../paper/energies.tex), analytic. | None |
| §6.2· Lemma 7 | R088. Three exact linear-programming polynomials on nested direction sets. | [counts](../checks/counts.py) and [Rodrigues check](../audit/rodrigues.py). | None |
| §§6.3–6.6· Nonnegative sums and their expansion | R100, R123, R134, R140. Zero-degree augmentation, multiplicity, localized harmonics, repeated indices and all pair and triple coefficients. | [coefficients](../cert/coeff.json), [kernel](../checks/kernel.py), [ordered examples](../audit/ordered.py). The examples are consistency checks only. | None |
| §6.7 and §7.2· Triangle transfer | R029 and R043. Cyclic cancellation in all 64 shell assignments and regrouping modulo translations. | Field `H` and the exact cyclic identities checked by [kernel](../checks/kernel.py). | None |
| §6· Proposition 8, §§8.1–8.5 | R140. Verify (D), (P), (T), matrix signs, domain covers and constrained Bernstein tests. | [kernel](../checks/kernel.py), [univariate paths](../cert/univariate.json), [traversal data](../cert/coverage.json), [independent](../audit/independent.py). | None |
| §§7.1–7.3 and §8.6 | R018a, R018b, R140. Laguerre transform, signs, Poisson summation, removal of the self-pair, monotonicity and strict rational separation. | [assembly](../paper/assembly.tex), [kernel](../checks/kernel.py), [independent](../audit/independent.py). | None |
| §8.7· Alternative checks | R075, R088, R140, R146. A second internal implementation of key finite tests. | [audit folder](../audit), [run instructions](verification.md). | None |

## Boundary and sign checks

- The true shells are half open. The programs cover their closed extensions, including a separate test for an opposite edge at or beyond 2.546. A single triangle always uses one consistent assignment at its three vertices.
- In third-order inclusion–exclusion a **lower** estimate on the double intersection and an **upper** estimate on each triple intersection are needed. The outer loss is charged once. A box containing a degenerate lens may use zero as a lower bound.
- The positive sums count ordered indices before grouping. Repeated indices affect both singletons and pairs. The factor for a fixed pair is $n-2$ in a set of size $n\ge2$. Empty and singleton sets require no payments.
- The sum over the other centres omits the self-term only. Period translates of the same representative at nonzero displacement are included. The Fourier expression has a nonnegative contribution from every nonzero frequency.
- The final inequality is for an average over cells. No individual cell volume bound of 16 is assumed. The arbitrary-packing step uses only the volume estimate of Lemma 2.

The auxiliary method-limitation checks R141 and R144 have no edge in this dependency graph.
