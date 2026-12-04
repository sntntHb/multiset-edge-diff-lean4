# FORM-20436: Realizing Every Integer Difference `dim_m(G) - edim_m(G) = k` in Pure Lean 4

[![Verify Lean 4](https://github.com/sntntHb/multiset-edge-diff-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/multiset-edge-diff-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24817230.svg)](https://doi.org/10.5281/zenodo.24817230)

Machine-checked resolution of **FORM-20436** — the open problem in Section 7.4 of:

> Farhan, Klavžar, Kuziak, and Yero, *"Multiset resolvability parameters in graphs: A survey with new results and open problems"*, `arXiv:2607.10311` (July 2026).

## Zenodo Archive

- **Version `v1.0.0` DOI:** [`10.5281/zenodo.24817230`](https://doi.org/10.5281/zenodo.24817230)
- **Concept DOI (all versions):** [`10.5281/zenodo.24817229`](https://doi.org/10.5281/zenodo.24817229)

## Main Result

For every integer $k \in \mathbb{Z}$, there exists a finite connected simple graph $G$ on `Fin n` whose multiset dimension $\mathrm{dim}_m(G)$ and edge multiset dimension $\mathrm{edim}_m(G)$ satisfy:

$$\mathrm{dim}_m(G) - \mathrm{edim}_m(G) = k.$$

Formalized in [MultisetEdgeDiff.lean](MultisetEdgeDiff.lean) (`MultisetEdgeDiff.main_difference_realization`) using **pure Lean 4.36.0 core** with zero external imports, zero warnings, and standard axioms only: `[propext, Classical.choice, Quot.sound]`.

## Constructions

| Regime of $k \in \mathbb{Z}$ | Graph Family | Vertices | Edges | $\mathrm{dim}_m(G)$ | $\mathrm{edim}_m(G)$ | Difference |
|---|---|---|---|---|---|---|
| $k = 0$ | Path $P_3$ | $3$ | $2$ | $1$ | $1$ | $0$ |
| $k < 0$ ($r = 3 - k \ge 4$) | $A_r$ (last gadget mirrored) | $6r$ | $8r - 1$ | $3$ | $r$ | $3 - r = k$ |
| $k > 0$ ($r = k + 3 \ge 4$) | $B_r$ (bipartite, gap-0 length 3) | $8r + 1$ | $9r$ | $r$ | $3$ | $r - 3 = k$ |

## Verification

- **Lean 4.36.0 (pure core):**
  ```bash
  lean MultisetEdgeDiff.lean
  ```
  Exits with code `0`, zero errors/warnings, and prints:
  ```text
  'MultisetEdgeDiff.main_difference_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

- **Independent Python verifier (pure stdlib):**
  ```bash
  python verify_all.py
  ```
  Independently verifies all distance formulas, multiset invariants, cut/twin arguments, brute-force small-case tightness at $r = 4$, forbidden-token cleanliness, and Lean 4 compilation.

## License

MIT License ([LICENSE](LICENSE)).
