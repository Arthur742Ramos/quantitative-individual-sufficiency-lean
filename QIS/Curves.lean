module

public import QIS.Regret
public import QIS.Robust

/-! Variational comparison over arbitrary state/action laws, including those requiring
positive regret under both information structures. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Regret

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))

/-- The identity coupling verifies exact sufficiency for every finite information structure. -/
theorem self_zero : Comparison.R P P (fun i s ↦ s i) (fun i s ↦ s i) = 0 := by
  classical
  let C : Coupling P P := {
    weight := fun ω s t ↦ if s = t then P.weight ω s else 0
    nonneg := fun ω s t ↦ by split <;> first | apply P.nonneg | rfl
    left := fun ω s ↦ by simp
    right := fun ω t ↦ by simp }
  apply (zero_iff_individually_sufficient P P rfl).mpr
  refine ⟨C,fun _ r ↦ point r,?_⟩
  rintro i ⟨ω,s,z⟩
  have hf (t : (j : I) → S j) :
      (if t i = z then (if s = t then P.weight ω s else 0) else 0) =
        if s = t then (if s i = z then P.weight ω s else 0) else 0 := by
    by_cases h : s = t
    · subst t; simp
    · simp [h]
  simp only [Duality.informationResidual,C,hf,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases he : s i = z <;> simp [point,he]

omit [Nonempty I] [∀ i, Nonempty (S i)] in
/-- Every joint outcome law with the given state marginal is attained by some normalized
rule, including in the presence of null states. -/
theorem feasible_of_prior {A : Type} [Fintype A] (ν : Information Ω A)
    (h : P.prior = ν.prior) (fallback : Law A) :
    ∃ σ : Ω → ((i : I) → S i) → Law A, outcome P σ = ν.weight := by
  refine ⟨fun ω _ ↦ conditional (ν.weight ω) (ν.nonneg ω) fallback,?_⟩
  funext ω a
  simp only [outcome,← Finset.sum_mul]
  change P.prior ω * _ = _
  rw [h]
  exact mass_mul_conditional _ _ _ _

variable (prior : P.prior = Q.prior)
include prior

theorem fixedMinimum_transport {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : Game I Ω A) (ν : Ω → ((i : I) → A i) → ℝ)
    (feasible : ∃ σ, outcome P σ = ν) :
    fixedMinimum G (fun i t ↦ t i) Q ν - fixedMinimum G (fun i s ↦ s i) P ν ≤
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) := by
  classical
  let o (i : I) (s : (j : I) → S j) := s i
  let n (i : I) (t : (j : I) → T j) := t i
  obtain ⟨σ,hs,hmin,_⟩ := fixedMinimum_attained G o P ν feasible
  obtain ⟨C,hC⟩ := robust_transport P Q prior
  let fa := point (fun i ↦ Classical.choice (inferInstance : Nonempty (A i)))
  obtain ⟨hout,hreg⟩ := hC A G σ fa _ ((maximum_le_iff G o P σ _).mp hmin.le)
  have ht : outcome Q (C.rule σ fa) = ν := (funext fun ω ↦ funext (hout ω)).trans hs
  obtain ⟨_,_,hy,hb⟩ := fixedMinimum_attained G n Q ν ⟨_,ht⟩
  have hh := (hy.ge.trans (hb _ ht)).trans ((maximum_le_iff G n Q _ _).mpr hreg)
  linarith

/-- Range of target minus source regret curves over one common payoff game and outcome.
A feasible source rule here is arbitrary. -/
def curveDifferences : Set ℝ :=
  {v | ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
    letI := hF
    letI := hN
    ∃ (G : Game I Ω A) (ν : Ω → ((i : I) → A i) → ℝ), (∃ σ, outcome P σ = ν) ∧
      fixedMinimum G (fun i t ↦ t i) Q ν - fixedMinimum G (fun i s ↦ s i) P ν = v}

/-- The largest shift in the minimum-regret curve is attained and equals the exact cost
originally defined using only source equilibria. -/
theorem R_isGreatest_curveDifferences : IsGreatest (curveDifferences P Q)
    (Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)) := by
  classical
  constructor
  · obtain ⟨A,hF,hN,data⟩ := (R_isGreatest_minima P Q prior).1
    let : (i : I) → Fintype (A i) := hF
    let : (i : I) → Nonempty (A i) := hN
    obtain ⟨G,ν,⟨σ,hσ,hs⟩,hc⟩ := data
    refine ⟨A,hF,hN,G,ν,⟨σ,hs⟩,?_⟩
    have hself := sharp_tolerance_feasible P P rfl
    rw [self_zero P] at hself
    obtain ⟨τ,he,hreg⟩ := hself.2 A G σ hσ
    have ht : outcome P τ = ν := (funext fun ω ↦ funext (he ω)).trans hs
    obtain ⟨τ',_,hmin,hle⟩ := fixedMinimum_attained G (fun i s ↦ s i) P ν ⟨τ,ht⟩
    have hh := (hmin.ge.trans (hle τ ht)).trans ((maximum_le_iff G _ P τ 0).mpr hreg)
    have h0 := (maximum_nonneg G _ P τ').trans hmin.le
    rw [hc,le_antisymm hh h0,sub_zero]
  · rintro _ ⟨A,hF,hN,data⟩
    let : (i : I) → Fintype (A i) := hF
    let : (i : I) → Nonempty (A i) := hN
    obtain ⟨G,ν,hν,rfl⟩ := data
    exact fixedMinimum_transport P Q prior G ν hν

end QIS.Regret
