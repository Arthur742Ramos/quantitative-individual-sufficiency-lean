module

public import QIS.Main

/-! Comparison of arbitrary, possibly approximate, recommendation rules and the directed
triangle inequality. The same optimal coupling transports all games and decision rules. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS

namespace Game
variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype S] [Fintype T]
  {Act Old New : I → Type} [∀ i, Fintype (Act i)] [∀ i, Fintype (Old i)]
  [∀ i, Fintype (New i)] (G : Game I Ω Act)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

def Within (P : Information Ω S) (σ : Ω → S → Law ((i : I) → Act i)) (e : ℝ) : Prop :=
  ∀ i (d : Old i → Act i → Act i), G.deviate o P σ i d - G.follow P σ i ≤ e

/-- Every transported response is dominated by an explicitly admissible source response,
up to the player's statistical cost. No source obedience hypothesis is needed. -/
theorem transferred_response {P : Information Ω S} {Q : Information Ω T}
    (C : Coupling P Q) (σ : Ω → S → Law (∀ i, Act i)) (fa : Law (∀ i, Act i))
    (i : I) [Nonempty (New i)] (d : New i → Act i → Act i) (g : Old i → Law (New i)) :
    ∃ e : Old i → Act i → Act i,
      G.deviate n Q (C.rule σ fa) i d - G.follow Q (C.rule σ fa) i ≤
        G.deviate o P σ i e - G.follow P σ i + Rows.distance (C.rows (o i) (n i)) g := by
  classical
  let m := C.rows (o i) (n i)
  let h (_ : Old i) (z : New i) (x : Ω × S) := Rows.expected (σ x.1 x.2)
    (fun a ↦ G.utility i x.1 (Function.update a i (d z (a i))))
  have hb (r z x) : h r z x ∈ Set.Icc 0 1 := Rows.expected_mem_unit _ _ (fun a ↦ G.bounded i x.1 _)
  choose z₀ _ hz using (fun r : Old i ↦ Finset.univ.exists_max_image
    (fun z : New i ↦ ∑ x, Rows.old m r x * h r z x) Finset.univ_nonempty)
  let e (r : Old i) (a : Act i) := d (z₀ r) a
  have ht := Rows.transport_test m g (fun r x ↦ h r (z₀ r) x) h hb
    (fun r z ↦ hz r z (Finset.mem_univ z))
  have hold : Rows.follows m (fun r x ↦ h r (z₀ r) x) = G.deviate o P σ i e := by
    unfold Rows.follows
    simp only [m,C.old_rows]
    rw [Finset.sum_comm]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Fintype.sum_prod_type]
    rfl
  have hnew : Rows.value m h = G.deviate n Q (C.rule σ fa) i d := by
    unfold deviate
    rw [C.transport_payoff,C.integrate_rows]
  have hf : G.follow Q (C.rule σ fa) i = G.follow P σ i := by
    unfold follow
    rw [C.transport_payoff]
    simp only [← Finset.sum_mul,C.left,payoff]
  rw [hold,hnew] at ht
  exact ⟨e,by rw [hf]; linarith⟩

end Game

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T U : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (U i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Nonempty (U i)]
  (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
  (H : Information Ω ((i : I) → U i)) (prior : P.prior = Q.prior)

include prior

/-- One coupling serves every finite game, every recommendation rule and every initial
regret tolerance. Exact state--action reproduction commutes with the transport. -/
theorem robust_transport :
    ∃ C : Coupling P Q, ∀ (A : I → Type) [∀ i, Fintype (A i)] (G : Game I Ω A)
      (σ : Ω → ((i : I) → S i) → Law ((i : I) → A i)) (fa : Law ((i : I) → A i)) (e : ℝ),
      G.Within (fun i s ↦ s i) P σ e →
        Comparison.sameOutcome P Q σ (C.rule σ fa) ∧
        G.Within (fun i t ↦ t i) Q (C.rule σ fa)
          (e + Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)) := by
  classical
  let o (i : I) (s : (j:I) → S j) := s i
  let n (i : I) (t : (j:I) → T j) := t i
  let seed := independentCoupling P Q prior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  obtain ⟨C,g,hC⟩ := Duality.eta_minimizer P Q o n seed ft
  refine ⟨C,?_⟩
  intro A _ G σ fa e hσ
  refine ⟨C.rule_preserves_outcome σ fa,?_⟩
  intro i d
  obtain ⟨d',hd⟩ := G.transferred_response o n C σ fa i d (g i)
  rw [operational_eq_statistical P Q prior,hC]
  let k := Duality.informationResidual P o n (C.weight,fun j r ↦ (g j r).weight)
  have hi : tv (k i) 0 ≤ Duality.maxTV k :=
    Finset.le_sup' (s := Finset.univ) (fun j ↦ tv (k j) 0) (Finset.mem_univ i)
  exact hd.trans (add_le_add (hσ i d') ((Duality.rows_distance_eq_residual C o n g i).le.trans hi))

/-- Directed triangle inequality for three structures sharing the state prior. -/
theorem operational_triangle (prior' : Q.prior = H.prior) :
    Comparison.R P H (fun i s ↦ s i) (fun i u ↦ u i) ≤
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) +
      Comparison.R Q H (fun i t ↦ t i) (fun i u ↦ u i) := by
  classical
  have hp := sharp_tolerance_feasible P Q prior
  have hq := sharp_tolerance_feasible Q H prior'
  obtain ⟨C,hC⟩ := robust_transport Q H prior'
  apply csInf_le ⟨0,fun _ h ↦ h.1⟩
  refine ⟨add_nonneg hp.1 hq.1,?_⟩
  intro A _ _ G σ hσ
  obtain ⟨τ,he,ht⟩ := hp.2 A G σ hσ
  let fa := point (fun i ↦ Classical.choice (inferInstance : Nonempty (A i)))
  obtain ⟨hf,hr⟩ := hC A G τ fa _ ht
  exact ⟨C.rule τ fa,fun ω a ↦ (hf ω a).trans (he ω a),hr⟩

end QIS
