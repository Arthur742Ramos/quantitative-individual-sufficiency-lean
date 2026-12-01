module

public import QIS.PositiveRows

/-!
Uniform lower bound for truthful row values in the finite decision test.
The statements use raw source-row weights, including observations of zero probability.
-/

@[expose] public section
open scoped BigOperators

namespace QIS.UniformFloor

noncomputable section

variable {Ω S T O Z : Type} [Fintype Z] [Nonempty Z]

/-- A decision maximizing a finite table at one state and source profile. -/
def topDecision (f : Z → ℝ) : Z :=
  Classical.choose (Finset.univ.exists_max_image f Finset.univ_nonempty)

theorem le_topDecision (f : Z → ℝ) (z : Z) : f z ≤ f (topDecision f) :=
  (Classical.choose_spec (Finset.univ.exists_max_image f Finset.univ_nonempty)).2 z (Finset.mem_univ z)

def offset (v : Ω × S × Z → ℝ) (ω : Ω) (s : S) : ℝ :=
  1 - v (ω, s, topDecision fun z ↦ v (ω, s, z))

def normalized (v : Ω × S × Z → ℝ) (y : Ω × S × Z) : ℝ :=
  v y + offset v y.1 y.2.1

theorem normalized_bounded (v : Ω × S × Z → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    (y : Ω × S × Z) : normalized v y ∈ Set.Icc 0 1 := by
  obtain ⟨ω, s, z⟩ := y
  have h₁ := (hv (ω, s, z)).1
  have h₂ := (hv (ω, s, topDecision fun z ↦ v (ω, s, z))).2
  have h₃ := le_topDecision (fun z ↦ v (ω, s, z)) z
  change 0 ≤ v (ω, s, z) + (1 - _) ∧ v (ω, s, z) + (1 - _) ≤ 1
  constructor <;> linarith

theorem normalized_at_top (v : Ω × S × Z → ℝ) (ω : Ω) (s : S) :
    normalized v (ω, s, topDecision fun z ↦ v (ω, s, z)) = 1 := by
  simp [normalized, offset]

theorem one_le_sum (v : Ω × S × Z → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1) (ω : Ω) (s : S) :
    1 ≤ ∑ z, normalized v (ω, s, z) := by
  classical
  calc
    1 = normalized v (ω,s,topDecision fun z ↦ v (ω,s,z)) := (normalized_at_top v ω s).symm
    _ ≤ _ := Finset.single_le_sum (f := fun z ↦ normalized v (ω,s,z))
      (fun j _ ↦ (normalized_bounded v hv (ω,s,j)).1) (Finset.mem_univ _)

open Duality
variable [Fintype Ω] [Fintype S] (P : Information Ω S) (o : S → O) (v : Ω × S × Z → ℝ)

def rowOffset (r : O) : ℝ := by
  classical
  exact ∑ ω, ∑ s, (if o s = r then P.weight ω s else 0) * offset v ω s

theorem normalized_rowValue (r : O) (z : Z) :
    sourceRowValue P o (normalized v) r z = sourceRowValue P o v r z + rowOffset P o v r := by
  classical
  simp only [sourceRowValue, normalized, rowOffset, mul_add, Finset.sum_add_distrib]

theorem same_row_ranking (r : O) (z z' : Z) :
    sourceRowValue P o (normalized v) r z ≤ sourceRowValue P o (normalized v) r z' ↔
      sourceRowValue P o v r z ≤ sourceRowValue P o v r z' := by
  simp only [normalized_rowValue, add_le_add_iff_right]

theorem same_gain [Fintype T] {Q : Information Ω T} (C : Coupling P Q)
    (n : T → Z) (z₀ : O → Z) :
    decisionGain C o n (normalized v) z₀ = decisionGain C o n v z₀ := by
  simp only [decisionGain, normalized, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, C.left]
  ring

/-- The mass-weighted statement includes null old observations without a chosen posterior. -/
theorem weighted_floor (hv : ∀ y, v y ∈ Set.Icc 0 1) (r : O) (z₀ : Z)
    (hbest : ∀ z, sourceRowValue P o v r z ≤ sourceRowValue P o v r z₀) :
    reportMass P o r ≤ (Fintype.card Z : ℝ) * sourceRowValue P o (normalized v) r z₀ := by
  classical
  let m (ω : Ω) (s : S) := if o s = r then P.weight ω s else 0
  have hm (ω s) : 0 ≤ m ω s := by
    dsimp [m]
    split <;> first | exact P.nonneg _ _ | exact le_rfl
  calc
    reportMass P o r = ∑ ω, ∑ s, m ω s * 1 := by simp [reportMass, m]
    _ ≤ ∑ ω, ∑ s, m ω s * ∑ z, normalized v (ω,s,z) :=
      Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (one_le_sum v hv ω s) (hm ω s)
    _ = ∑ ω, ∑ z, ∑ s, m ω s * normalized v (ω,s,z) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z, sourceRowValue P o (normalized v) r z := Finset.sum_comm
    _ ≤ ∑ _ : Z, sourceRowValue P o (normalized v) r z₀ :=
      Finset.sum_le_sum fun z _ ↦ (same_row_ranking P o v r z z₀).2 (hbest z)
    _ = _ := by simp

/-- At positive old observations the truthful conditional payoff is at least 1 / |Z|. -/
theorem conditional_floor (hv : ∀ y, v y ∈ Set.Icc 0 1) (r : O) (z₀ : Z)
    (hm : 0 < reportMass P o r)
    (hbest : ∀ z, sourceRowValue P o v r z ≤ sourceRowValue P o v r z₀) :
    1 / (Fintype.card Z : ℝ) ≤ sourceRowValue P o (normalized v) r z₀ / reportMass P o r := by
  have hc : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ hc hm).2
  simpa only [one_mul, mul_comm (sourceRowValue _ _ _ _ _)] using weighted_floor P o v hv r z₀ hbest

section Certificate

variable {I Ω' S' T' : Type} [Fintype I] [Nonempty I] [Fintype Ω'] [Fintype S'] [Fintype T']
  {Old New : I → Type} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)] [∀ i, Nonempty (New i)]

/-- A single bounded, normalized statistical witness for all common couplings, with a
mass-weighted floor determined only by each player's own target decision alphabet. -/
theorem strategic_certificate_with_floor (P' : Information Ω' S') (Q' : Information Ω' T')
    (o' : (i : I) → S' → Old i) (n' : (i : I) → T' → New i)
    (seed : Coupling P' Q') (fallback : (i : I) → Law (New i)) :
    ∃ p : Law I, ∃ w : Residual (fun i ↦ Ω' × S' × New i), ∃ z₀ : (i : I) → Old i → New i,
      (∀ i y, w i y ∈ Set.Icc 0 1) ∧
      (∀ i ω s, ∃ z, w i (ω,s,z) = 1) ∧
      (∀ i r z, sourceRowValue P' (o' i) (w i) r z ≤ sourceRowValue P' (o' i) (w i) r (z₀ i r)) ∧
      (∀ i r, reportMass P' (o' i) r ≤
        (Fintype.card (New i) : ℝ) * sourceRowValue P' (o' i) (w i) r (z₀ i r)) ∧
      ∀ C : Coupling P' Q', Comparison.eta P' Q' o' n' ≤
        ∑ i, p i * decisionGain C (o' i) (n' i) (w i) (z₀ i) := by
  obtain ⟨p,v,z₀,hv,hbest,hcert⟩ := strategic_certificate P' Q' o' n' seed fallback
  refine ⟨p, fun i ↦ normalized (v i), z₀, fun i ↦ normalized_bounded (v i) (hv i),
    fun i ω s ↦ ⟨_, normalized_at_top (v i) ω s⟩, ?_, ?_, ?_⟩
  · exact fun i r z ↦ (same_row_ranking P' (o' i) (v i) r z (z₀ i r)).2 (hbest i r z)
  · exact fun i r ↦ weighted_floor P' (o' i) (v i) (hv i) r (z₀ i r) (hbest i r)
  · intro C
    simpa only [same_gain] using hcert C

end Certificate

end
end QIS.UniformFloor
