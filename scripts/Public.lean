module

import QIS

/-! Compile this client using only the public entry point. -/
open QIS

#check operational_eq_statistical
#check quantitative_individual_sufficiency
#check zero_iff_individually_sufficient
#check PosteriorMinimum.one_minimizer_all_fallbacks
#check Rows.gap_with_fiberwise_choices
#check SingleAgent.operational_eq_deficiency
#check robust_transport
#check operational_triangle
#check Regret.fixedMinimum_attained
#check Regret.R_eq_sup_min
#check Regret.R_isGreatest_curveDifferences
#check Elicitation.attaining_certificate
#check SingleAgent.attaining_certificate_of_equiv
#check Sharpness.lower_constant_sharp
#check Sharpness.upper_constant_sharp
#check Scoring.separation

example {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (null : mass p = 0) (f : Law X) : conditional p hp f = f :=
  conditional_null p hp f null

/-- The fair-state equality does not extend to a biased state. -/
example (f : Law (Bool × Unit)) :
    let p : ℝ := 1/4
    let hp : p ∈ Set.Icc 0 (1/2 : ℝ) := by norm_num
    Comparison.R (Sharpness.trivial p hp) (Sharpness.revealing p hp)
      Sharpness.oldObs Sharpness.newObs <
    Comparison.delta (Sharpness.trivial p hp) (Sharpness.revealing p hp)
      Sharpness.oldObs Sharpness.newObs f := by
  dsimp only
  obtain ⟨hR,_,hδ⟩ := Sharpness.bernoulli_values (1/4) (by norm_num) f
  rw [hR,hδ]
  norm_num
