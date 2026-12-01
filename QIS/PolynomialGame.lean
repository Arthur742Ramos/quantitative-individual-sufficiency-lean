module

public import QIS.AffineVerification
public import QIS.Elicitation
public import QIS.UniformFloor

/-! A player reports a signal, presents one token, chooses a decision, and holds one
foreign seed. Both profile laws and responses use the resulting finite action spaces. -/

@[expose] public noncomputable section

namespace QIS.PolynomialGame

open scoped BigOperators
open AffineVerification
open Elicitation (Profile rowWeight)

variable {I Ω F : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
variable {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

abbrev Action (S T : I → Type) (F : Type) (i : I) := (S i × F × T i) × Seed F

omit [Fintype I] [DecidableEq I] [Field F] [DecidableEq F] in
theorem card_action (i : I) :
    Fintype.card (Action S T F i) = Fintype.card (S i) * Fintype.card F ^ 3 * Fintype.card (T i) := by
  simp only [Action, Seed, Fintype.card_prod]
  ring

def reports (a : Profile (Action S T F)) : Profile S := fun i ↦ (a i).1.1

variable (ver : Equiv.Perm I) (hne : ∀ i, ver i ≠ i) (label : (i : I) → S i ↪ F)

def advice (z₀ : (i : I) → S i → T i) (s : Profile S) (K : I → Seed F) :
    Profile (Action S T F) := fun i ↦ ((s i, eval (K i) (label i (s i)), z₀ i (s i)), K (ver.symm i))

abbrev sourceRule (z₀ : (i : I) → S i → T i) (ω : Ω) (s : Profile S) : Law (Profile (Action S T F)) :=
  ReportedOutcome.rule (advice ver label z₀) ω s

def utility (v : (i : I) → Ω → Profile S → T i → ℝ) (i : I) (ω : Ω)
    (a : Profile (Action S T F)) : ℝ :=
  if eval (a (ver i)).2 (label i (a i).1.1) = (a i).1.2.1 then
    v i ω (reports a) (a i).1.2.2 else 0

def game (v : (i : I) → Ω → Profile S → T i → ℝ) (hv : ∀ i ω s z, v i ω s z ∈ Set.Icc (0:ℝ) 1) :
    Game I Ω (Action S T F) where
  utility := utility ver label v
  bounded i ω a := by
    unfold utility
    split
    · exact hv _ _ _ _
    · exact ⟨le_rfl,zero_le_one⟩

omit [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype F] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] in
theorem utility_advice (v : (i : I) → Ω → Profile S → T i → ℝ) (z₀ : (i : I) → S i → T i)
    (ω : Ω) (s : Profile S) (K : I → Seed F) (i : I) :
    utility ver label v i ω (advice ver label z₀ s K) = v i ω s (z₀ i (s i)) := by
  have h : reports (advice ver label z₀ s K) = s := rfl
  simp [utility,h,advice]

omit [Fintype I] [Fintype Ω] [Fintype F] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] in
include hne in
theorem utility_update (v : (i : I) → Ω → Profile S → T i → ℝ) (z₀ : (i : I) → S i → T i)
    (ω : Ω) (s : Profile S) (K : I → Seed F) (i : I) (a : Action S T F i) :
    utility ver label v i ω (Function.update (advice ver label z₀ s K) i a) =
      if eval (K i) (label i a.1.1) = a.1.2.1 then
        v i ω (Function.update s i a.1.1) a.1.2.2 else 0 := by
  have hr : reports (Function.update (advice ver label z₀ s K) i a) = Function.update s i a.1.1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp [reports]
    · simp [reports,advice,Function.update_of_ne hj]
  simp [utility, hr,Function.update_of_ne (hne i),advice]

omit [Field F] [DecidableEq F] in
/-- Hold every other independent seed fixed when summing over the player's private seed. -/
private theorem sum_seed_profiles (i j : I) (h : j ≠ i) (V : Seed F → Seed F → ℝ) (b : ℝ)
    (hb : ∀ a, (∑ k, V k a) ≤ ∑ _ : Seed F, b) :
    (∑ K : I → Seed F, V (K i) (K j)) ≤ ∑ _ : I → Seed F, b := by
  classical
  let Other := {j : I // j ≠ i} → Seed F
  let split : (I → Seed F) ≃ Other × Seed F :=
    (Equiv.piSplitAt i (fun _ ↦ Seed F)).trans (Equiv.prodComm _ _)
  calc
    _ = ∑ y : Other × Seed F, V y.2 (y.1 ⟨j,h⟩) := split.sum_comp _
    _ ≤ ∑ _ : Other × Seed F, b := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun a _ ↦ hb _
    _ = _ := (split.sum_comp (fun _ ↦ b)).symm

section BCE
variable [∀ i, DecidableEq (S i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
  (v : (i : I) → Ω → Profile S → T i → ℝ) (hv : ∀ i ω s z, v i ω s z ∈ Set.Icc (0:ℝ) 1)
  (z₀ : (i : I) → S i → T i)

include hne in
/-- Source obedience against all responses to the complete private action. Row
inequalities are multiplied by their probability, so no support assumption is needed. -/
theorem source_obedient
    (hb : ∀ i r z, Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r z ≤
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r (z₀ i r))
    (hf : ∀ i r, mass (rowWeight P i r) ≤ (Fintype.card F : ℝ) *
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r (z₀ i r)) :
    (game ver label v hv).Obedient (fun i s ↦ s i) P (sourceRule ver label z₀) := by
  classical
  intro i r e
  let w := rowWeight P i r
  let score (u : S i) (z : T i) := ∑ x, w x * v i x.1 (Function.update x.2 i u) z
  let b := score r (z₀ i r)
  let d (c : F) (h : Seed F) := (e ((r,c,z₀ i r),h)).1
  let result (k h : Seed F) :=
    let a := d (eval k (label i r)) h
    if eval k (label i a.1) = a.2.1 then score a.1 a.2.2 else 0
  have row z : score r z =
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r z :=
    Elicitation.weighted_true P i r (v i) z
  have hw x : 0 ≤ w x := by dsimp [w,rowWeight]; split <;> first | apply P.nonneg | rfl
  have key (h : Seed F) : (∑ k, result k h) ≤ ∑ _ : Seed F, b := by
    apply adaptive_bound (label i) r (fun c ↦ d c h) score b (mass w)
    · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw _) (hv _ _ _ _).1
    · intro u z
      exact Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hw x) (hv _ _ _ _).2
    · intro z; simpa only [b,row] using hb i r z
    · simpa only [b,row] using hf i r
  have dev (K : I → Seed F) :
      (∑ x, w x * utility ver label v i x.1
        (Function.update (advice ver label z₀ x.2 K) i (e (advice ver label z₀ x.2 K i)))) =
      result (K i) (K (ver.symm i)) := by
    let a := d (eval (K i) (label i r)) (K (ver.symm i))
    calc
      _ = ∑ x, w x * (if eval (K i) (label i a.1) = a.2.1 then
            v i x.1 (Function.update x.2 i a.1) a.2.2 else 0) := by
        apply Finset.sum_congr rfl; intro x _
        by_cases hr : x.2 i = r
        · simp only [utility_update ver hne, a, d, advice, hr]
        · simp [w,rowWeight,hr]
      _ = _ := by
        change _ = if eval (K i) (label i a.1) = a.2.1 then score a.1 a.2.2 else 0
        split <;> simp [*,score]
  have follow (K : I → Seed F) :
      (∑ x, w x * utility ver label v i x.1 (advice ver label z₀ x.2 K)) = b := by
    apply Finset.sum_congr rfl; intro x _
    by_cases hr : x.2 i = r
    · simp only [utility_advice,← hr,Function.update_eq_self]
    · simp [w,rowWeight,hr]
  change (∑ x, w x * Rows.expected (push uniform (advice ver label z₀ x.2))
      (fun a ↦ utility ver label v i x.1 (Function.update a i (e (a i))))) ≤
    ∑ x, w x * Rows.expected (push uniform (advice ver label z₀ x.2)) (utility ver label v i x.1)
  rw [ReportedOutcome.average,ReportedOutcome.average]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [dev,follow]
  apply sum_seed_profiles i (ver.symm i) _ result b key
  intro h
  exact hne i ((congrArg ver h).symm.trans (ver.apply_symm_apply i))

/-- A unilateral response can retain its own report, token and seed and replace the decision. -/
def switch {i : I} (t : T i) (a : Action S T F i) : Action S T F i :=
  ((a.1.1,a.1.2.1,t),a.2)

omit [∀ i, DecidableEq (S i)] in
include hne in
/-- One projection of the exact target law gives all players' statistical gains. -/
theorem realizes_gain (τ : Ω → Profile T → Law (Profile (Action S T F)))
    (he : Comparison.sameOutcome P Q (sourceRule ver label z₀) τ) (i : I) :
    (game ver label v hv).deviate (fun j t ↦ t j) Q τ i switch -
      (game ver label v hv).follow Q τ i =
      Duality.decisionGain (ReportedOutcome.coupling reports (advice ver label z₀) (fun _ _ ↦ rfl)
        P Q τ he) (fun s ↦ s i) (fun t ↦ t i) (fun y ↦ v i y.1 y.2.1 y.2.2) (z₀ i) := by
  apply ReportedOutcome.gain reports (advice ver label z₀) (fun _ _ ↦ rfl) P Q τ he
  · intro ω _ s K; exact utility_advice ver label v z₀ ω s K i
  · intro ω t s K
    change utility ver label v i ω (Function.update (advice ver label z₀ s K) i
      (switch (t i) (advice ver label z₀ s K i))) = _
    simp [utility_update ver hne,switch,advice,Function.update_eq_self]

end BCE
end QIS.PolynomialGame
