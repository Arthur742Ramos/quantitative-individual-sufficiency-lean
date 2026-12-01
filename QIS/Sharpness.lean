module

public import QIS.SingleAgent

/-!
# Sharp constants for the revealing Bernoulli experiment

One player initially has a constant signal. Its new signal reveals a binary payoff state.
All formulas below refer to the comparison of these two actual information structures.
-/

@[expose] public noncomputable section

namespace QIS.Sharpness

open Finset

def bernoulli (p : ℝ) (θ : Bool) : ℝ := if θ then p else 1 - p

variable (p : ℝ) (hp : p ∈ Set.Icc 0 (1/2 : ℝ))

include hp in
theorem prob_nonneg (θ : Bool) : 0 ≤ bernoulli p θ := by
  cases θ <;> simp [bernoulli] <;> linarith [hp.1, hp.2]

theorem sum_bernoulli : (∑ θ, bernoulli p θ) = 1 := by simp [bernoulli]

def trivial : Information Bool Unit where
  weight θ _ := bernoulli p θ
  nonneg θ _ := prob_nonneg p hp θ
  total := by simpa using sum_bernoulli p

def revealing : Information Bool Bool where
  weight θ t := if θ = t then bernoulli p θ else 0
  nonneg θ t := by split <;> first | exact prob_nonneg p hp θ | rfl
  total := by simpa using sum_bernoulli p

theorem common_prior : (trivial p hp).prior = (revealing p hp).prior := by
  funext θ
  simp [Information.prior, mass, trivial, revealing]

def coupling : Coupling (trivial p hp) (revealing p hp) where
  weight θ _ t := (revealing p hp).weight θ t
  nonneg θ _ t := (revealing p hp).nonneg θ t
  left θ _ := by simp [revealing, trivial]
  right _ _ := by simp

variable (C : Coupling (trivial p hp) (revealing p hp))

private theorem row (z θ : Bool) :
    C.rows id id () z (θ, ()) = if θ = z then bernoulli p θ else 0 := by
  have h : ∀ θ t, C.weight θ () t = (revealing p hp).weight θ t := fun θ t => by
    simpa using C.right θ t
  simp [Coupling.rows, h, revealing]

private theorem oldrow (θ : Bool) :
    Rows.old (C.rows id id) () (θ, ()) = bernoulli p θ := by
  simpa [trivial] using C.old_rows (id : Unit → Unit) (id : Bool → Bool) () (θ, ())

theorem kernel_cost (g : Unit → Law Bool) :
    Rows.distance (C.rows id id) g = p + (1 - 2 * p) * g () true := by
  have hg : g () true + g () false = 1 := by simpa [mass, Fintype.sum_bool] using (g ()).sum_one
  have hf : g () false = 1 - g () true := by linarith
  have hg1 (z : Bool) : g () z ≤ 1 := by
    cases z <;> linarith [(g ()).nonneg false, (g ()).nonneg true]
  have habs (θ z : Bool) :
      |C.rows id id () z (θ, ()) - g () z * Rows.old (C.rows id id) () (θ, ())| =
        bernoulli p θ * (if θ = z then 1 - g () z else g () z) := by
    rw [row, oldrow]
    by_cases h : θ = z
    · simp only [h, ↓reduceIte]
      rw [show bernoulli p z - g () z * bernoulli p z = bernoulli p z * (1 - g () z) by ring,
        abs_of_nonneg (mul_nonneg (prob_nonneg p hp z) (sub_nonneg.mpr (hg1 z)))]
    · simp only [h, ↓reduceIte, zero_sub, abs_neg]
      rw [abs_of_nonneg (mul_nonneg ((g ()).nonneg z) (prob_nonneg p hp θ)), mul_comm]
  simp only [Rows.distance, tv, Fintype.sum_unique, Fintype.sum_prod_type, habs]
  simp [bernoulli, hf]
  ring

theorem posterior_cost (f : Law (Bool × Unit)) :
    Rows.gap (C.rows id id) (C.rows_nonneg id id) f = 2 * p * (1-p) := by
  let ft := point false
  let m := C.rows id id
  let g := Rows.canonical m (C.rows_nonneg id id) ft
  have hm : mass (Rows.old m ()) = 1 := by
    simp only [m, mass, Fintype.sum_prod_type, Fintype.sum_unique]
    change (∑ θ, Rows.old (C.rows id id) () (θ, ())) = 1
    simpa only [oldrow p hp C] using sum_bernoulli p
  have ht : mass (m () true) = p := by
    simp [m, mass, Fintype.sum_prod_type, row, bernoulli]
  have hcanon := Rows.old_mass_mul_canonical m (C.rows_nonneg id id) ft () true
  change mass (Rows.old m ()) * g () true = mass (m () true) at hcanon
  rw [hm, ht, one_mul] at hcanon
  rw [Rows.gap_eq_canonical_distance _ _ f ft, kernel_cost]
  change p + (1-2*p) * g () true = _
  rw [hcanon]
  ring

abbrev oldObs (_ : Unit) : Unit → Unit := id
abbrev newObs (_ : Unit) : Bool → Bool := id

/-- Exact optimized values for the Bernoulli family, valid at both endpoints. -/
theorem bernoulli_values (f : Law (Bool × Unit)) :
    Comparison.R (trivial p hp) (revealing p hp) oldObs newObs = p ∧
    Comparison.eta (trivial p hp) (revealing p hp) oldObs newObs = p ∧
    Comparison.delta (trivial p hp) (revealing p hp) oldObs newObs f = 2 * p * (1-p) := by
  let P := trivial p hp
  let Q := revealing p hp
  let C₀ := coupling p hp
  have hf : p ∈ Comparison.free P Q oldObs newObs := by
    refine ⟨hp.1, C₀, fun _ _ => point false, fun i => ?_⟩
    simp [oldObs, newObs, kernel_cost, point, C₀]
  have he : Comparison.eta P Q oldObs newObs = p := by
    refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hf) (le_csInf ⟨_, hf⟩ ?_)
    rintro e ⟨_, C', g, h⟩
    have hi := h ()
    change Rows.distance (C'.rows id id) (g ()) ≤ e at hi
    rw [kernel_cost p hp C'] at hi
    linarith [mul_nonneg (by linarith [hp.2] : 0 ≤ 1 - 2*p) ((g () ()).nonneg true)]
  have hfp : 2*p*(1-p) ∈ Comparison.posterior P Q oldObs newObs f := by
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) hp.1) (by linarith [hp.2]), C₀, fun _ => ?_⟩
    exact (posterior_cost p hp C₀ f).le
  have hd : Comparison.delta P Q oldObs newObs f = 2*p*(1-p) := by
    refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hfp) (le_csInf ⟨_, hfp⟩ ?_)
    rintro e ⟨_, C', h⟩
    exact (posterior_cost p hp C' f).ge.trans (h ())
  have hl : Comparison.eta P Q oldObs newObs ≤ Comparison.R P Q oldObs newObs :=
    SingleAgent.eta_le_R_of_equiv P Q (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Bool)
      (common_prior p hp)
  have hu := (Comparison.upper_and_statistical_bounds P Q oldObs newObs
    (fun _ => point false) f C₀).1
  exact ⟨(le_antisymm hu hl).trans he, he, hd⟩

/-- No number strictly larger than one half can serve as the universal lower coefficient. -/
theorem lower_constant_sharp (c : ℝ) (hc : 1/2 < c) (f : Law (Bool × Unit)) :
    ∃ p : ℝ, ∃ hp : p ∈ Set.Icc 0 (1/2 : ℝ), 0 < p ∧
      Comparison.R (trivial p hp) (revealing p hp) oldObs newObs <
        c * Comparison.delta (trivial p hp) (revealing p hp) oldObs newObs f := by
  let p := (2*c - 1) / (4*c)
  have hc0 : 0 < c := by linarith
  have hden : 0 < 4*c := by positivity
  have hpos : 0 < p := div_pos (by linarith) hden
  have hhalf : p ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith)
  let hp : p ∈ Set.Icc 0 (1/2 : ℝ) := ⟨hpos.le, hhalf⟩
  obtain ⟨hR, _, hδ⟩ := bernoulli_values p hp f
  refine ⟨p, hp, hpos, ?_⟩
  rw [hR, hδ]
  have hpc : p * (4*c) = 2*c-1 := div_mul_cancel₀ _ hden.ne'
  have hg : 1 < c * (2*(1-p)) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hg hpos]

/-- The fair revealing experiment attains the universal upper coefficient one. -/
theorem upper_constant_sharp (f : Law (Bool × Unit)) :
    let hp : (1/2 : ℝ) ∈ Set.Icc 0 (1/2 : ℝ) := by norm_num
    Comparison.R (trivial (1/2) hp) (revealing (1/2) hp) oldObs newObs = 1/2 ∧
    Comparison.delta (trivial (1/2) hp) (revealing (1/2) hp) oldObs newObs f = 1/2 := by
  dsimp only
  obtain ⟨hR, _, hδ⟩ := bernoulli_values (1/2) (by norm_num) f
  exact ⟨hR, by norm_num at hδ ⊢; exact hδ⟩

end QIS.Sharpness
