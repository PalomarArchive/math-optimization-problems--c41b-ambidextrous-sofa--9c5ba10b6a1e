module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Challenge: Upper Bound on the Ambidextrous Moving Sofa Constant (`C_{41b}`)

Defines planar rigid motions (`rot2`, `rigidMotion`), the unit-width Z-shaped corridor
`ZCorridor M` with corner separation `M`, unrestricted continuous ambidextrous moving sofas
`IsAmbidextrousSofa`, planar area `area`, and the supremum constant `C_41b`, and states
that every unrestricted ambidextrous moving sofa has area at most `2 * √2 - 1`
(`≈ 1.828427`), establishing `1 ≤ C_41b ≤ 2 * √2 - 1 < 22195 / 10000`.
-/

@[expose] public section

namespace C41b

/-- Counterclockwise planar rotation by angle `θ`. -/
noncomputable def rot2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Planar rigid motion `p ↦ rot2 θ p + v`. -/
noncomputable def rigidMotion (θ : ℝ) (v p : ℝ × ℝ) : ℝ × ℝ :=
  rot2 θ p + v

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
def sqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Entry horizontal arm `(-∞, 1] × [0, 1]` of the unit-width Z-corridor. -/
def EntryArm : Set (ℝ × ℝ) :=
  { p | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

/-- Middle vertical arm `[0, 1] × [0, M + 1]` of the unit-width Z-corridor. -/
def MidArm (M : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ M + 1 }

/-- Exit horizontal arm `[0, ∞) × [M, M + 1]` of the unit-width Z-corridor. -/
def ExitArm (M : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ M ≤ p.2 ∧ p.2 ≤ M + 1 }

/-- Unit-width Z-shaped corridor with vertical corner separation `M`. -/
def ZCorridor (M : ℝ) : Set (ℝ × ℝ) :=
  EntryArm ∪ MidArm M ∪ ExitArm M

/-- A set `S ⊆ ℝ × ℝ` is an ambidextrous moving sofa if it navigates a unit-width
Z-shaped corridor with sufficiently separated corners (`M > 1`, every pair of points
has Euclidean distance strictly less than `(M - 1) / 2`)
from `EntryArm` to `ExitArm M` via an unrestricted continuous rigid motion. -/
def IsAmbidextrousSofa (S : Set (ℝ × ℝ)) : Prop :=
  ∃ M : ℝ, 1 < M ∧
    (∀ p ∈ S, ∀ q ∈ S, sqDist p q < ((M - 1) / 2) ^ 2) ∧
    ∃ (θ : ℝ → ℝ) (v : ℝ → ℝ × ℝ),
      Continuous θ ∧ Continuous v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, rigidMotion (θ t) (v t) '' S ⊆ ZCorridor M) ∧
      rigidMotion (θ 0) (v 0) '' S ⊆ EntryArm ∧
      rigidMotion (θ 1) (v 1) '' S ⊆ ExitArm M

/-- Planar Lebesgue area of `S ⊆ ℝ × ℝ`. -/
noncomputable def area (S : Set (ℝ × ℝ)) : ℝ :=
  (MeasureTheory.volume S).toReal

/-- The ambidextrous moving sofa constant `C_{41b}`: supremum of areas of ambidextrous sofas. -/
noncomputable def C_41b : ℝ :=
  sSup { a : ℝ | ∃ S : Set (ℝ × ℝ), IsAmbidextrousSofa S ∧ a = area S }

/-- Upper bound `C_{41b} ≤ 2 * √2 - 1 < 22195 / 10000` on the ambidextrous moving sofa
constant for continuous rigid motions, together with the unit-square lower bound `1 ≤ C_{41b}`. -/
theorem c41b_ambidextrous_sofa_upper_bound :
    (1 : ℝ) ≤ C_41b ∧
    C_41b ≤ 2 * Real.sqrt 2 - 1 ∧
    C_41b < (22195 : ℝ) / (10000 : ℝ) := by
  sorry

end C41b
