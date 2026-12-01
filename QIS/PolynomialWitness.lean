module

public import QIS.PolynomialGame
public import QIS.PolynomialParameters
public import QIS.Regret

/-! Exact attainment with a polynomial number of actions per player. The common
coupling and worst deviation are selected only after the game and its source outcome. -/

@[expose] public noncomputable section

namespace QIS.PolynomialGame

open scoped BigOperators
open Elicitation (Profile rowWeight)

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
variable {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)

include hprior in
/-- Any sufficiently large finite field and fixed-point-free verifier permutation give
an exact witness. The displayed switch changes only the player's private decision. -/
theorem field_attains {F : Type} [Field F] [Fintype F]
    (ver : Equiv.Perm I) (hne : ∀ i, ver i ≠ i) (label : (i : I) → S i ↪ F)
    (hT : ∀ i, Fintype.card (T i) ≤ Fintype.card F) :
    ∃ (G : Game I Ω (Action S T F)) (σ : Ω → Profile S → Law (Profile (Action S T F))),
      G.Obedient (fun i s ↦ s i) P σ ∧
      Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) =
        Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∧
      ∀ τ, Comparison.sameOutcome P Q σ τ → ∃ i,
        Comparison.eta P Q (fun j s ↦ s j) (fun j t ↦ t j) ≤
          G.deviate (fun j t ↦ t j) Q τ i switch - G.follow Q τ i := by
  classical
  let o (i : I) (s : Profile S) := s i
  let n (i : I) (t : Profile T) := t i
  let fallback (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  let seed := independentCoupling P Q hprior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  obtain ⟨p,v,z₀,hv,_,hb,hfloor,cert⟩ :=
    UniformFloor.strategic_certificate_with_floor P Q o n seed fallback
  let u (i : I) (ω : Ω) (s : Profile S) (z : T i) := v i (ω,s,z)
  have hu i ω s z := hv i (ω,s,z)
  let G := game ver label u hu
  let σ := sourceRule (Ω := Ω) ver label z₀
  have floor (i : I) (r : S i) :
      mass (rowWeight P i r) ≤ (Fintype.card F : ℝ) * Duality.sourceRowValue P (o i) (v i) r (z₀ i r) := by
    have hm : mass (rowWeight P i r) = Duality.reportMass P (o i) r := by
      simp only [mass,rowWeight,Duality.reportMass,Fintype.sum_prod_type,o]
    rw [hm]
    exact (hfloor i r).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT i)
      (Duality.sourceRowValue_nonneg P (o i) (v i) (fun y ↦ (hv i y).1) _ _))
  have obedient : G.Obedient o P σ := source_obedient ver hne label P u hu z₀ hb floor
  have gain (τ) (he : Comparison.sameOutcome P Q σ τ) : ∃ i,
      Comparison.eta P Q o n ≤ G.deviate n Q τ i switch - G.follow Q τ i := by
    let C := ReportedOutcome.coupling reports (advice ver label z₀) (fun _ _ ↦ rfl) P Q τ he
    let g (i : I) := G.deviate n Q τ i switch - G.follow Q τ i
    have hg i : g i = Duality.decisionGain C (o i) (n i) (v i) (z₀ i) :=
      realizes_gain ver hne label P Q u hu z₀ τ he i
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
    refine ⟨i,(cert C).trans ?_⟩
    calc
      _ = ∑ j, p j * g j := by simp only [hg]
      _ ≤ ∑ j, p j * g i := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (p.nonneg j)
      _ = g i := by rw [← Finset.sum_mul,show (∑ j, p j) = 1 from p.sum_one,one_mul]
  refine ⟨G,σ,obedient,Regret.fixedMinimum_eq_of_witness P Q hprior G σ obedient ?_,gain⟩
  intro τ hτ
  obtain ⟨i,hi⟩ := gain τ hτ
  exact ⟨i,switch,hi⟩

end QIS.PolynomialGame

namespace QIS

open PolynomialParameters
open Elicitation (Profile)

/-- For at least two players one bounded finite game attains the full operational value
at a single obedient source outcome. Its action count is exact for every player, using
the least covering power of two. Every exact target reproduction has a private response
attaining at least the operational threshold. -/
theorem exact_polynomial_attainment {I Ω : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype Ω]
    {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
      letI := hF
      letI := hN
      (∀ i, Fintype.card (A i) = Fintype.card (S i) * tagCount S T ^ 3 * Fintype.card (T i)) ∧
      ∃ (G : Game I Ω A) (σ : Ω → Profile S → Law (Profile A)),
        G.Obedient (fun i s ↦ s i) P σ ∧
        Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) =
          Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∧
        (∃ τ, Comparison.sameOutcome P Q σ τ ∧ Regret.maximum G (fun i t ↦ t i) Q τ =
          Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)) ∧
        ∀ τ, Comparison.sameOutcome P Q σ τ → ∃ (i : I) (d : T i → A i → A i),
          Comparison.R P Q (fun j s ↦ s j) (fun j t ↦ t j) ≤
            G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i := by
  classical
  let F := BinaryField S T
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = tagCount S T := by
    rw [← Nat.card_eq_fintype_card]; exact card_binaryField S T
  let label (i : I) : S i ↪ F := Classical.choice (Function.Embedding.nonempty_of_card_le
    (((source_le_bound S T i).trans (tagCount_spec S T).1).trans hq.ge))
  have hT i : Fintype.card (T i) ≤ Fintype.card F :=
    ((target_le_bound S T i).trans (tagCount_spec S T).1).trans hq.ge
  obtain ⟨G,σ,hσ,hmin,hgain⟩ := PolynomialGame.field_attains P Q hprior
    (cyclicVerifier I) cyclicVerifier_ne label hT
  refine ⟨PolynomialGame.Action S T F,inferInstance,inferInstance,?_,G,σ,hσ,hmin,?_,?_⟩
  · intro i; rw [PolynomialGame.card_action,hq]
  · obtain ⟨τ₀,hτ₀,_⟩ := (sharp_tolerance_feasible P Q hprior).2 _ G σ hσ
    obtain ⟨τ,hout,hreg,_⟩ := Regret.fixedMinimum_attained G (fun i t ↦ t i) Q (Regret.outcome P σ)
      ⟨τ₀, funext fun ω ↦ funext (hτ₀ ω)⟩
    exact ⟨τ,fun ω a ↦ congrFun (congrFun hout ω) a,hreg.trans hmin⟩
  · intro τ hτ
    obtain ⟨i,hi⟩ := hgain τ hτ
    exact ⟨i,PolynomialGame.switch,(operational_eq_statistical P Q hprior).le.trans hi⟩

end QIS
