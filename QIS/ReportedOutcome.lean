module

public import QIS.Comparison
public import QIS.Duality
public import QIS.Pushforward

/-! Projecting recoverable reports from joint recommendations. The seed type and the
distribution of target recommendations may differ across applications. -/

@[expose] public noncomputable section
open scoped BigOperators

namespace QIS.ReportedOutcome

variable {Ω S T A K : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]
  [Fintype K] [Nonempty K]

def rule (advice : S → K → A) (_ : Ω) (s : S) : Law A := push uniform (advice s)

omit [Fintype S] in
/-- Average the actual joint draw of advice by summing over its independent seed. -/
theorem average {X : Type} [Fintype X] (advice : S → K → A) (state : X → S)
    (w : X → ℝ) (u : X → A → ℝ) :
    (∑ x, w x * Rows.expected (push uniform (advice (state x))) (u x)) =
      (∑ k : K, ∑ x, w x * u x (advice (state x) k)) / Fintype.card K := by
  classical
  simp only [expected_push,expected_uniform,Function.comp_apply,← mul_div_assoc,
    Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

variable (reports : A → S) (advice : S → K → A) (hreport : ∀ s k, reports (advice s k) = s)
  (P : Information Ω S) (Q : Information Ω T) (τ : Ω → T → Law A)
  (he : Comparison.sameOutcome P Q (rule advice) τ)

/-- The very same coupling serves every player under a fixed exact reproduction. -/
def coupling : Coupling P Q where
  weight ω s t := Q.weight ω t * pushWeight (τ ω t).weight reports s
  nonneg ω s t := mul_nonneg (Q.nonneg ω t) ((push (τ ω t) reports).nonneg s)
  right ω t := by
    rw [← Finset.mul_sum]
    have h := (push (τ ω t) reports).sum_one
    change _ * mass _ = _
    rw [show mass (pushWeight (τ ω t).weight reports) = 1 from h,mul_one]
  left ω s := by
    classical
    have hf (a : A) :
        (∑ t, if reports a = s then Q.weight ω t * τ ω t a else 0) =
        ∑ u, if reports a = s then P.weight ω u * rule advice ω u a else 0 := by
      by_cases h : reports a = s
      · simpa only [h,↓reduceIte] using he ω a
      · simp only [h, ↓reduceIte,Finset.sum_const_zero]
    calc
      _ = ∑ a, ∑ t, if reports a = s then Q.weight ω t * τ ω t a else 0 := by
        simp only [pushWeight, Finset.mul_sum, mul_ite, mul_zero]
        exact Finset.sum_comm
      _ = ∑ u, P.weight ω u * Rows.expected (rule advice ω u) (fun a ↦ if reports a = s then 1 else 0) := by
        simp_rw [hf]
        rw [Finset.sum_comm]
        simp only [Rows.expected, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      _ = _ := by
        have hex (u : S) :
            Rows.expected (rule advice ω u) (fun a ↦ if reports a = s then 1 else 0) =
              if u = s then 1 else 0 := by
          rw [rule,expected_push]
          unfold Rows.expected
          simp only [Function.comp_apply, hreport]
          rw [← Finset.sum_mul, show (∑ k : K, (uniform : Law K) k) = 1 from uniform.sum_one,one_mul]
        simp only [hex,mul_ite,mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]

include he in
private theorem target_support (ω : Ω) (t : T) (a : A) (hw : Q.weight ω t * τ ω t a ≠ 0) :
    ∃ s k, advice s k = a := by
  classical
  by_contra! h
  have hi (s : S) : rule advice ω s a = 0 := by
    change pushWeight uniform.weight (advice s) a = 0
    simp [pushWeight,h s]
  have hz := he ω a
  simp only [hi,mul_zero,Finset.sum_const_zero] at hz
  exact hw ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    mul_nonneg (Q.nonneg ω t) ((τ ω t).nonneg a)).mp hz t (Finset.mem_univ t))

private theorem payoff_congr {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
    (P : Information X Y) (σ : X → Y → Law A) (u v : X → Y → A → ℝ)
    (h : ∀ x y a, P.weight x y * σ x y a ≠ 0 → u x y a = v x y a) :
    payoff P σ u = payoff P σ v := by
  simp only [payoff,Rows.expected,Finset.mul_sum,← mul_assoc]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro a _
  by_cases hz : P.weight x y * σ x y a = 0
  · simp only [hz,zero_mul]
  · rw [h x y a hz]

private theorem integral (v : Ω → S → T → ℝ) :
    (∑ ω, ∑ s, ∑ t, (coupling reports advice hreport P Q τ he).weight ω s t * v ω s t) =
      payoff Q τ (fun ω t a ↦ v ω (reports a) t) := by
  classical
  apply Finset.sum_congr rfl; intro ω _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  change (∑ s, Q.weight ω t * pushWeight (τ ω t).weight reports s * v ω s t) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [sum_push]
  rfl

/-- Payoff changes on truthful advice determine the gain against every exact reproducer,
including laws that correlate the new signals with the old mediator's randomization. -/
theorem gain {O Z : Type} (o : S → O) (n : T → Z) (v : Ω × S × Z → ℝ) (z₀ : O → Z)
    (follow deviate : Ω → T → A → ℝ)
    (hf : ∀ ω t s k, follow ω t (advice s k) = v (ω,s,z₀ (o s)))
    (hd : ∀ ω t s k, deviate ω t (advice s k) = v (ω,s,n t)) :
    payoff Q τ deviate - payoff Q τ follow =
      Duality.decisionGain (coupling reports advice hreport P Q τ he) o n v z₀ := by
  have h₀ : payoff Q τ follow = payoff Q τ (fun ω _ a ↦ v (ω,reports a,z₀ (o (reports a)))) := by
    apply payoff_congr
    intro ω t a ha
    obtain ⟨s,k,rfl⟩ := target_support advice P Q τ he ω t a ha
    simpa only [hreport] using hf ω t s k
  have h₁ : payoff Q τ deviate = payoff Q τ (fun ω t a ↦ v (ω,reports a,n t)) := by
    apply payoff_congr
    intro ω t a ha
    obtain ⟨s,k,rfl⟩ := target_support advice P Q τ he ω t a ha
    simpa only [hreport] using hd ω t s k
  rw [h₁,h₀,← integral reports advice hreport P Q τ he (fun ω s t ↦ v (ω,s,n t)),
    ← integral reports advice hreport P Q τ he (fun ω s _ ↦ v (ω,s,z₀ (o s)))]
  simp only [Duality.decisionGain, ← Finset.sum_mul, Coupling.left]

end QIS.ReportedOutcome
