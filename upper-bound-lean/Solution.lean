module

public import C41b.MotionReduction


@[expose] public section

namespace C41b

theorem c41b_ambidextrous_sofa_upper_bound :
    (1 : ℝ) ≤ C_41b ∧
    C_41b ≤ 2 * Real.sqrt 2 - 1 ∧
    C_41b < (22195 : ℝ) / (10000 : ℝ) :=
  c41b_main_bounds

end C41b
