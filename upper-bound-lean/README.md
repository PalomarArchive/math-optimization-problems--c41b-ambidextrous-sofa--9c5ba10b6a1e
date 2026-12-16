# Ambidextrous Moving Sofa Constant Upper Bound (`C_41b <= 2*sqrt(2) - 1`)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving

$$1 \le C_{41b} \le 2\sqrt{2} - 1 \approx 1.8284271 < \frac{22195}{10000}$$

for the ambidextrous moving sofa constant (`teorth/optimizationproblems` constant `41b`) over continuous rigid motions through a unit-width Z-shaped corridor (allowing non-monotone turning, middle-arm rotation, and backing up).

## Comparison with Prior Literature

- **Prior unstarred upper bound**: On `constants/41b.md`, the best unstarred upper bound comes from $C_{41b} \le C_{41a} = A_{\mathrm{Gerver}} \approx 2.21953166$ (`[Baek2024]`, arXiv:2411.19826), printed on `constants/41b.md` in truncated form as `2.2195` (note that `constants/41a.md` lists `[Baek2024]` as a starred entry `2.2195*`, with `[KR2018]` $2.37$ as the best published unstarred bound for $C_{41a}$). Note that $A_{\mathrm{Gerver}} > 2.2195$; our theorem proves both $C_{41b} \le 2\sqrt{2} - 1 \approx 1.8284271$ and the strict numerical inequality $C_{41b} < 22195/10000$.
- **Prior and tighter starred (unrefereed) candidates** on `teorth/optimizationproblems` `constants/41b.md`:
  - `[Pat2026]` (V. Patankar, 2026): previously posted the same one-angle bound $2\sqrt{2} - 1 \approx 1.8284271^*$ via a rotated triple-intersection four-case analysis under the monotone-rotation formulation (at most $90^\circ$ per turn). The present Lean 4.36.0 formalization adapts Patankar's one-angle bound and extends it by removing the monotonicity assumption (no first-presentation claim is made for the numerical value $2\sqrt{2} - 1$).
  - Tighter starred computer-assisted two-angle bounds: `[Kir2026]` (W. Kirschenman, 2026, $433/250 = 1.732^*$, which also introduces an unrestricted-motion reduction using diagonal slice bounds at $-45^\circ$ and $135^\circ$ and corner separation exceeding twice the sofa diameter; our `C41b/MotionReduction.lean` adapts this unrestricted-motion reduction for the one-angle $\pi/4$ case), `[Pinho2026]` ($1727/1000 = 1.727^*$), and `[Feng2026c41b]` ($4317/2500 = 1.7268^*$).
- **Other external works not listed on `constants/41b.md` at the time of writing**:
  - Ali Uyar (published 5 December 2026, predating this formalization), *An Unrestricted Machine-Checked Upper Bound of 413/250 = 1.652 for the Ambidextrous Moving Sofa Constant* ([aliuyar.dev](https://aliuyar.dev/math/ambidextrous-moving-sofa-1652/)): reports a tighter end-to-end Lean 4.34.0 / Mathlib v4.34.0 upper bound $413/250 = 1.652$ for compact connected planar sets under unrestricted continuous rigid motions (no monotonicity, symmetry, or angle-range restriction) in a sufficiently separated unit-width Z-corridor, using a 48-inclination rational Pythagorean schedule and an exact integer dual branch-and-bound certificate (605 files). Our formalization treats a strictly larger admissible class (omitting compactness, connectedness, and measurability) and proves the weaker closed-form one-angle bound $2\sqrt{2} - 1$ in 7 files without a branch-and-bound certificate.
  - [`vltanh/lean4-ambidextrous-sofa`](https://github.com/vltanh/lean4-ambidextrous-sofa) (2026), a Lean 4 formalization under a different formulation claiming optimality of Romik's ambidextrous sofa.

## Main Theorem (`Challenge.lean` / `Solution.lean`)

- `C41b.c41b_ambidextrous_sofa_upper_bound`: proves `1 ≤ C_41b`, `C_41b ≤ 2 * Real.sqrt 2 - 1`, and `C_41b < 22195 / 10000`, using only `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture

1. `Challenge.lean` / `C41b/Defs.lean`: `Challenge.lean` provides the standalone pure-Mathlib specification (planar rigid motions `rot2`, `rigidMotion`, the unit-width Z-shaped corridor `ZCorridor M`, continuous ambidextrous sofas `IsAmbidextrousSofa`, planar outer measure `area`, and `C_41b`); `C41b/Defs.lean` mirrors these definitions for `Solution.lean`.
2. `C41b/MeasureTools.lean`: Rigid-motion invariance of 2D Lebesgue measure (`volume_rigidMotion_image`), Fubini/Tonelli horizontal and vertical slice bounds, rotated strip intersection bounds (`1 / |cos θ|`, `1 / |sin θ|`), and the `√2` diagonal-slice bound for `ZCorridor M` at angles `-π/4` and `3π/4`.
3. `C41b/TripleIntersection.lean`: Four-case planar measure bound `volume_triple_intersection_le` (`volume (Band ∩ L1 a ∩ L2 b) ≤ ENNReal.ofReal (2 * √2 - 1)`) proved via `volume_band_rect_vert`, `volume_band_rect_horiz`, `slab_tradeoff_le`, and `unit_square_band_le`.
4. `C41b/MotionReduction.lean`: Frame normalization; assuming `area S > 2 * √2 - 1`, diagonal slice bounds confine the normalized rotation angle to `(-π/4, 3π/4)`; single-point crossing times `t₁, t₂` into the middle vertical arm; intermediate value theorem extraction of `θ = π/4` in both corners; and assembly of `1 ≤ C_41b ≤ 2√2 - 1`.
5. `AxiomAudit.lean`: Uses `#guard_msgs` to verify that `C41b.c41b_ambidextrous_sofa_upper_bound` depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Scope & Modeling Choices

`IsAmbidextrousSofa` omits `IsConnected`, `IsCompact`, and `MeasurableSet`, measures area via `(MeasureTheory.volume S).toReal` (Lebesgue outer measure), and expresses "sufficiently far apart" corners by requiring some `M > 1` such that every pair of points in `S` has Euclidean distance less than `(M - 1) / 2`. Each relaxation enlarges the admissible class, so the upper bound implies the corresponding upper bound on compact, connected, measurable sofas. The lower bound `1 ≤ C_41b` is witnessed by the unit square `[0, 1] × [0, 1]`.

## Build & Verification

```bash
lake build
```

Prepared with AI assistance.
