module

public import QIS.Elicitation
public import QIS.PositiveRows

/-! Exact multi-player realization of the statistical minimax certificate. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Elicitation

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
variable {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
variable (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
  (seed : Coupling P Q) (ft : (i : I) → Law (T i))

omit [Nonempty I] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] in
private theorem mass_rowWeight (i : I) (r : S i) :
    mass (rowWeight P i r) = Duality.reportMass P (fun s ↦ s i) r := by
  classical
  simp only [mass,rowWeight,Duality.reportMass,Fintype.sum_prod_type]

include seed ft

omit [∀ i, Nonempty (T i)] in
/-- One finite normalized game and one obedient source rule witness the universal value.
The test is fixed before the target reproducer is chosen. Every switch uses only the
player's new signal and private recommendation. -/
theorem attaining_certificate (ver : I → I) (hne : ∀ i, ver i ≠ i) :
    ∃ M : ℕ, ∃ G : Game I Ω (Action S T (M+1)),
      ∃ σ : Ω → Profile S → Law (Profile (Action S T (M+1))),
        G.Obedient (fun i s ↦ s i) P σ ∧ ∀ τ, Comparison.sameOutcome P Q σ τ →
          ∃ i, Comparison.eta P Q (fun j s ↦ s j) (fun j t ↦ t j) ≤
            G.deviate (fun j t ↦ t j) Q τ i switch - G.follow Q τ i := by
  classical
  let o (i : I) (s : Profile S) := s i
  let n (i : I) (t : Profile T) := t i
  obtain ⟨p,v,z₀,hv,hb,cert⟩ := Duality.strategic_certificate P Q o n seed ft
  let V (i : I) := Duality.liftRow P (o i) (v i) (z₀ i)
  let b (j : (i : I) × S i) := Duality.floorValue P (o j.1) (v j.1) (z₀ j.1) j.2
  have hnonneg (i y) := (hv i y).1
  let j₀ : I := Classical.choice inferInstance
  have : Nonempty ((i : I) × S i) := ⟨⟨j₀,Classical.choice inferInstance⟩⟩
  obtain ⟨N,hpos,hN⟩ := Authentication.exists_tag_count b (fun j ↦
    Duality.floorValue_pos P (o j.1) (v j.1) (z₀ j.1) (hnonneg j.1) j.2)
  cases N with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hpos)
  | succ M =>
    let u (i : I) (ω : Ω) (s : Profile S) (z : T i) := V i (ω,s,z)
    have hu (i ω s z) := Duality.liftRow_bounded P (o i) (v i) (z₀ i) (hv i) (ω,s,z)
    let G := game (N := M+1) ver hne u hu
    let σ := sourceRule (N := M+1) (Ω := Ω) z₀
    have hbest (i r z) : Duality.sourceRowValue P (o i) (V i) r z ≤
        Duality.sourceRowValue P (o i) (V i) r (z₀ i r) := by
      dsimp only [V]
      rw [Duality.liftRow_value P (o i) (v i) (z₀ i) (hnonneg i) (hb i),
        Duality.liftRow_value P (o i) (v i) (z₀ i) (hnonneg i) (hb i)]
      exact add_le_add (hb i r z) le_rfl
    have hfloor (i r) : mass (rowWeight P i r) / (M+1 : ℕ) ≤
        Duality.sourceRowValue P (o i) (V i) r (z₀ i r) := by
      rw [mass_rowWeight,div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left (hN ⟨i,r⟩) (Duality.reportMass_nonneg P (o i) r)).trans
        (Duality.floorValue_le_row P (o i) (v i) (z₀ i) (hnonneg i) (hb i) r)
    refine ⟨M,G,σ,source_obedient ver hne P u hu z₀ hbest hfloor,?_⟩
    intro τ he
    let C := reportedCoupling P Q z₀ τ he
    let gain (i : I) := G.deviate n Q τ i switch - G.follow Q τ i
    have hg (i) : gain i = Duality.decisionGain C (o i) (n i) (v i) (z₀ i) :=
      (realizes_gain ver hne P Q u hu z₀ τ he i).trans <|
        Duality.liftRow_gain P (o i) (v i) (z₀ i) (hnonneg i) (hb i) C (n i)
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image gain Finset.univ_nonempty
    refine ⟨j,(cert C).trans ?_⟩
    calc
      _ = ∑ i, p i * gain i := by simp only [hg]
      _ ≤ ∑ i, p i * gain j :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (p.nonneg i)
      _ = gain j := by rw [← Finset.sum_mul,show (∑ i, p i) = 1 from p.sum_one,one_mul]

/-- The exact operational lower bound whenever each player has another verifier. -/
theorem eta_le_R (ver : I → I) (hne : ∀ i, ver i ≠ i) :
    Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i) ≤
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) := by
  classical
  let o (i : I) (s : Profile S) := s i
  let n (i : I) (t : Profile T) := t i
  obtain ⟨M,G,σ,hσ,hg⟩ := attaining_certificate P Q seed ft ver hne
  obtain ⟨e,he⟩ := Comparison.free_nonempty P Q o n ft seed
  apply le_csInf ⟨e,Comparison.free_to_operational P Q o n he⟩
  intro b hb
  obtain ⟨τ,heτ,hbτ⟩ := hb.2 (Action S T (M+1)) G σ hσ
  obtain ⟨i,hi⟩ := hg τ heτ
  exact hi.trans (hbτ i switch)

end QIS.Elicitation
