module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


@[expose] public section

namespace C41b

noncomputable def rot2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

noncomputable def rigidMotion (θ : ℝ) (v p : ℝ × ℝ) : ℝ × ℝ :=
  rot2 θ p + v

def sqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def EntryArm : Set (ℝ × ℝ) :=
  { p | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

def MidArm (M : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ M + 1 }

def ExitArm (M : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ M ≤ p.2 ∧ p.2 ≤ M + 1 }

def ZCorridor (M : ℝ) : Set (ℝ × ℝ) :=
  EntryArm ∪ MidArm M ∪ ExitArm M

def IsAmbidextrousSofa (S : Set (ℝ × ℝ)) : Prop :=
  ∃ M : ℝ, 1 < M ∧
    (∀ p ∈ S, ∀ q ∈ S, sqDist p q < ((M - 1) / 2) ^ 2) ∧
    ∃ (θ : ℝ → ℝ) (v : ℝ → ℝ × ℝ),
      Continuous θ ∧ Continuous v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, rigidMotion (θ t) (v t) '' S ⊆ ZCorridor M) ∧
      rigidMotion (θ 0) (v 0) '' S ⊆ EntryArm ∧
      rigidMotion (θ 1) (v 1) '' S ⊆ ExitArm M

noncomputable def area (S : Set (ℝ × ℝ)) : ℝ :=
  (MeasureTheory.volume S).toReal

noncomputable def C_41b : ℝ :=
  sSup { a : ℝ | ∃ S : Set (ℝ × ℝ), IsAmbidextrousSofa S ∧ a = area S }

end C41b
