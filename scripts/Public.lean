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
#check AffineVerification.pairEquiv
#check AffineVerification.adaptive_bound
#check PolynomialParameters.cyclicVerifier_isCycle
#check PolynomialParameters.tagCount_spec
#check PolynomialGame.source_obedient
#check PolynomialGame.realizes_gain
#check PolynomialGame.field_attains
#check exact_polynomial_attainment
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

/-- A two-player model with two source and three target signals uses 384 actions per player. -/
example (i : Bool) : Fintype.card (PolynomialGame.Action (fun _ : Bool ↦ Fin 2)
    (fun _ : Bool ↦ Fin 3) (Fin 4) i) = 384 := by
  rw [PolynomialGame.card_action]
  norm_num

example : PolynomialParameters.tagCount (fun _ : Bool ↦ Fin 2) (fun _ : Bool ↦ Fin 3) = 4 := by
  norm_num [PolynomialParameters.tagCount, PolynomialParameters.bound, Nat.clog_of_two_le]

/-- An observation of a label twice does not determine both affine coefficients. -/
example : ¬ Function.Injective (fun k : AffineVerification.Seed (ZMod 2) ↦
    (AffineVerification.eval k 0, AffineVerification.eval k 0)) := by
  intro h
  have he := @h (0,0) (1,0) (by simp [AffineVerification.eval])
  exact zero_ne_one (congrArg Prod.fst he)

/-- A singleton player set cannot supply a foreign verifier. -/
example : ¬ ∃ perm : Equiv.Perm Unit, ∀ i, perm i ≠ i := by
  rintro ⟨perm,h⟩
  exact h () (Subsingleton.elim _ _)

section IndependentProducts
open QIS.IndependentProduct

#check product_player_bound
#check left_player_bound
#check right_player_bound
#check eta_product_bounds
#check operational_product_bounds
#check identical_factor
#check deterministic_value
#check FairBits.factor_value
#check FairBits.same_player
#check FairBits.different_players

example : ¬ value (productInfo FairBits.oldBits FairBits.oldBits)
    (productInfo (FairBits.newBits false) (FairBits.newBits false)) ≤ 1/2 := by
  rw [FairBits.same_player]; norm_num

example : ¬ value (productInfo FairBits.oldBits FairBits.oldBits)
    (productInfo (FairBits.newBits false) (FairBits.newBits true)) = 3/4 := by
  rw [FairBits.different_players]; norm_num

end IndependentProducts
