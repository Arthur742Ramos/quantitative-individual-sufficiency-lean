module

public import QIS.Main

/-!
# Fixed-outcome minimum regret

The outcome is the complete joint state/action law. The target rule ranges over
normalized recommendations on every state and target signal, including prior-null rows.
Its regret takes the finite maximum over players and all deterministic private responses.
-/

@[expose] public noncomputable section

namespace QIS.Regret

open Finset

variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  [Fintype S] [Fintype T] {Old New : I → Type} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  {Act : I → Type} [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)]

/-- The state/action distribution alone, after marginalizing the original signals. -/
def outcome {A : Type} [Fintype A] (P : Information Ω S) (σ : Ω → S → Law A) (ω : Ω) (a : A) : ℝ :=
  ∑ s, P.weight ω s * σ ω s a

/-- Ex ante gain maximized over players and functions of only own signal and own advice. -/
def maximum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (τ : Ω → T → Law ((i : I) → Act i)) : ℝ := by
  classical
  exact univ.sup' univ_nonempty fun i => univ.sup' univ_nonempty fun d : New i → Act i → Act i =>
    G.deviate n Q τ i d - G.follow Q τ i

theorem gain_le_maximum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (τ : Ω → T → Law ((i : I) → Act i)) (i : I) (d : New i → Act i → Act i) :
    G.deviate n Q τ i d - G.follow Q τ i ≤ maximum G n Q τ := by
  classical
  exact (le_sup' (s := univ) (fun d => G.deviate n Q τ i d - G.follow Q τ i) (mem_univ d)).trans
    (le_sup' (s := univ) (fun j => univ.sup' univ_nonempty
      (fun d => G.deviate n Q τ j d - G.follow Q τ j)) (mem_univ i))

theorem maximum_nonneg (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (τ : Ω → T → Law ((i : I) → Act i)) : 0 ≤ maximum G n Q τ := by
  have h := gain_le_maximum G n Q τ (Classical.arbitrary I) (fun _ a => a)
  simpa [Game.deviate, Game.follow] using h

theorem maximum_le_iff (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (τ : Ω → T → Law ((i : I) → Act i)) (e : ℝ) :
    maximum G n Q τ ≤ e ↔ ∀ i d, G.deviate n Q τ i d - G.follow Q τ i ≤ e := by
  classical
  exact ⟨fun h i d => (gain_le_maximum G n Q τ i d).trans h,
    fun h => sup'_le _ _ fun i _ => sup'_le _ _ fun d _ => h i d⟩

/-- Minimum value at a prescribed state/action outcome. Attainment is proved below
whenever that outcome admits exact reproduction. -/
def fixedMinimum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → ((i : I) → Act i) → ℝ) : ℝ :=
  sInf {v | ∃ τ, outcome Q τ = ν ∧ maximum G n Q τ = v}

private def arrayPayoff {A : Type} [Fintype A] (Q : Information Ω T) (w : Ω → T → A → ℝ)
    (u : Ω → T → A → ℝ) : ℝ := ∑ ω, ∑ t, Q.weight ω t * ∑ a, w ω t a * u ω t a

private def arrayMaximum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (w : Ω → T → ((i : I) → Act i) → ℝ) : ℝ := by
  classical
  exact univ.sup' univ_nonempty fun i => univ.sup' univ_nonempty fun d : New i → Act i → Act i =>
    arrayPayoff Q w (fun ω t a => G.utility i ω (Function.update a i (d (n i t) (a i)))) -
      arrayPayoff Q w (fun ω _ a => G.utility i ω a)

private theorem continuous_arrayMaximum (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) : Continuous (arrayMaximum G n Q) := by
  classical
  unfold arrayMaximum
  apply Continuous.finset_sup'_apply
  intro i _
  apply Continuous.finset_sup'_apply
  intro d _
  unfold arrayPayoff
  fun_prop

private def feasible {A : Type} [Fintype A] (Q : Information Ω T) (ν : Ω → A → ℝ) :
    Set (Ω → T → A → ℝ) :=
  {w | (∀ ω t, w ω t ∈ Duality.weightSimplex A) ∧ ∀ ω a, ∑ t, Q.weight ω t * w ω t a = ν ω a}

private theorem compact_feasible {A : Type} [Fintype A] (Q : Information Ω T) (ν : Ω → A → ℝ) :
    IsCompact (feasible Q ν) := by
  have hk : IsCompact {w : Ω → T → A → ℝ | ∀ ω t, w ω t ∈ Duality.weightSimplex A} := by
    simpa [Set.pi] using isCompact_univ_pi (fun _ : Ω =>
      isCompact_univ_pi (fun _ : T => Duality.isCompact_weightSimplex (I := A)))
  have hc : IsClosed {w : Ω → T → A → ℝ | ∀ ω a, ∑ t, Q.weight ω t * w ω t a = ν ω a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ω => isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const
  exact hk.inter_right hc

private theorem rule_mem {A : Type} [Fintype A] (Q : Information Ω T) (ν : Ω → A → ℝ)
    (τ : Ω → T → Law A) (hτ : outcome Q τ = ν) :
    (fun ω t => (τ ω t).weight) ∈ feasible Q ν :=
  ⟨fun ω t => ⟨(τ ω t).nonneg, (τ ω t).sum_one⟩, fun ω a => congrFun (congrFun hτ ω) a⟩

/-- Every exactly reproducible fixed outcome has a least-regret normalized reproducer.
The same rule is evaluated against every player and private response. -/
theorem fixedMinimum_attained (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → ((i : I) → Act i) → ℝ) (hne : ∃ τ, outcome Q τ = ν) :
    ∃ τ, outcome Q τ = ν ∧ maximum G n Q τ = fixedMinimum G n Q ν ∧
      ∀ τ', outcome Q τ' = ν → maximum G n Q τ ≤ maximum G n Q τ' := by
  obtain ⟨τ₀, hτ₀⟩ := hne
  obtain ⟨w, hw, hmin⟩ := (compact_feasible Q ν).exists_isMinOn
    ⟨_, rule_mem Q ν τ₀ hτ₀⟩ (continuous_arrayMaximum G n Q).continuousOn
  let τ (ω t) : Law ((i : I) → Act i) := ⟨w ω t, (hw.1 ω t).1, (hw.1 ω t).2⟩
  have hout : outcome Q τ = ν := funext fun ω => funext fun a => hw.2 ω a
  have hle (τ' : Ω → T → Law ((i : I) → Act i)) (hτ' : outcome Q τ' = ν) :
      maximum G n Q τ ≤ maximum G n Q τ' := hmin (rule_mem Q ν τ' hτ')
  refine ⟨τ, hout, le_antisymm (le_csInf ⟨_, τ, hout, rfl⟩ ?_) ?_, hle⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    exact hle τ' hτ'
  · apply csInf_le (s := {v | ∃ τ', outcome Q τ' = ν ∧ maximum G n Q τ' = v})
    · exact ⟨0, fun _ ⟨τ', _, he⟩ => he ▸ maximum_nonneg G n Q τ'⟩
    · exact ⟨τ, hout, rfl⟩

/-- Values of all finite games and all BCE state/action outcomes of the source. A
source outcome belongs through the existence of an obedient rule inducing it. -/
def gameOutcomeMinima (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) : Set ℝ :=
  {r | ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
    letI := hF
    letI := hN
    ∃ (G : Game I Ω A) (ν : Ω → ((i : I) → A i) → ℝ),
      (∃ σ, G.Obedient o P σ ∧ outcome P σ = ν) ∧ fixedMinimum G n Q ν = r}

omit [∀ i, Fintype (Old i)] in
theorem minimum_mem (G : Game I Ω Act) (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (σ : Ω → S → Law ((i : I) → Act i))
    (hσ : G.Obedient o P σ) :
    fixedMinimum G n Q (outcome P σ) ∈ gameOutcomeMinima P Q o n :=
  ⟨Act, inferInstance, inferInstance, G, _, ⟨σ, hσ, rfl⟩, rfl⟩

omit [∀ i, Fintype (Old i)] in
private theorem upper_of_operational (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) {e : ℝ}
    (he : e ∈ Comparison.operational P Q o n) : e ∈ upperBounds (gameOutcomeMinima P Q o n) := by
  rintro r ⟨A, hF, hN, data⟩
  let : (i : I) → Fintype (A i) := hF
  let : (i : I) → Nonempty (A i) := hN
  obtain ⟨G, _, ⟨σ, hσ, rfl⟩, rfl⟩ := data
  obtain ⟨τ, hout, hd⟩ := he.2 A G σ hσ
  have hτ : outcome Q τ = outcome P σ := funext fun ω => funext (hout ω)
  obtain ⟨_, _, hminimum, hle⟩ := fixedMinimum_attained G n Q (outcome P σ) ⟨τ, hτ⟩
  exact hminimum.ge.trans ((hle τ hτ).trans ((maximum_le_iff G n Q τ e).mpr hd))

end QIS.Regret

namespace QIS.Regret

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
  (hprior : P.prior = Q.prior)

include hprior

/-- A fixed game and obedient source outcome attain the operational threshold if every
exact reproduction admits a deviation reaching the statistical value. -/
theorem fixedMinimum_eq_of_witness {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : Game I Ω A) (σ : Ω → ((i : I) → S i) → Law ((i : I) → A i))
    (hσ : G.Obedient (fun i s => s i) P σ)
    (hw : ∀ τ, Comparison.sameOutcome P Q σ τ → ∃ (i : I) (d : T i → A i → A i),
      Comparison.eta P Q (fun i s => s i) (fun i t => t i) ≤
        G.deviate (fun i t => t i) Q τ i d - G.follow Q τ i) :
    fixedMinimum G (fun i t => t i) Q (outcome P σ) =
      Comparison.R P Q (fun i s => s i) (fun i t => t i) := by
  let o (i : I) (s : (j : I) → S j) := s i
  let n (i : I) (t : (j : I) → T j) := t i
  have hr := sharp_tolerance_feasible P Q hprior
  obtain ⟨τ₀, hτ₀, _⟩ := hr.2 A G σ hσ
  obtain ⟨τ, hτ, hmin, _⟩ := fixedMinimum_attained G n Q (outcome P σ)
    ⟨τ₀, funext fun ω => funext (hτ₀ ω)⟩
  have hs : Comparison.sameOutcome P Q σ τ := fun ω a => congrFun (congrFun hτ ω) a
  obtain ⟨i, d, hgain⟩ := hw τ hs
  have ht := minimum_mem G P Q o n σ hσ
  exact le_antisymm (upper_of_operational P Q o n hr ht)
    ((operational_eq_statistical P Q hprior).le.trans (hgain.trans
      ((gain_le_maximum G n Q τ i d).trans hmin.le)))

private theorem mem_of_witness {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : Game I Ω A) (σ : Ω → ((i : I) → S i) → Law ((i : I) → A i))
    (hσ : G.Obedient (fun i s => s i) P σ)
    (hw : ∀ τ, Comparison.sameOutcome P Q σ τ → ∃ (i : I) (d : T i → A i → A i),
      Comparison.eta P Q (fun i s => s i) (fun i t => t i) ≤
        G.deviate (fun i t => t i) Q τ i d - G.follow Q τ i) :
    Comparison.R P Q (fun i s => s i) (fun i t => t i) ∈
      gameOutcomeMinima P Q (fun i s => s i) (fun i t => t i) := by
  rw [← fixedMinimum_eq_of_witness P Q hprior G σ hσ hw]
  exact minimum_mem G P Q _ _ σ hσ

/-- The supremum over all source BCE outcomes and finite games is attained. Each value
in this set is itself a minimum over normalized, exact-outcome target reproductions. -/
theorem R_isGreatest_minima :
    IsGreatest (gameOutcomeMinima P Q (fun i s => s i) (fun i t => t i))
      (Comparison.R P Q (fun i s => s i) (fun i t => t i)) := by
  classical
  refine ⟨?_, upper_of_operational P Q _ _ (sharp_tolerance_feasible P Q hprior)⟩
  rcases subsingleton_or_nontrivial I with h | h
  · obtain ⟨G, σ, hσ, htest⟩ := SingleAgent.attaining_certificate_of_equiv P Q
      (SingleAgent.ownEquiv S) (SingleAgent.ownEquiv T) hprior
    exact mem_of_witness P Q hprior G σ hσ (fun τ hτ =>
      ⟨Classical.arbitrary I, _, htest τ hτ (Classical.arbitrary I)⟩)
  · let seed := independentCoupling P Q hprior
      (point (fun i => Classical.choice (inferInstance : Nonempty (T i))))
    let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
    choose ver hne using (fun i : I => exists_ne i)
    obtain ⟨M, G, σ, hσ, htest⟩ := Elicitation.attaining_certificate P Q seed ft ver hne
    apply mem_of_witness P Q hprior G σ hσ
    intro τ hτ
    obtain ⟨i, hi⟩ := htest τ hτ
    exact ⟨i, Elicitation.switch, hi⟩

/-- The operational threshold equals the literal supremum of the fixed-outcome minima. -/
theorem R_eq_sup_min :
    Comparison.R P Q (fun i s => s i) (fun i t => t i) =
      sSup (gameOutcomeMinima P Q (fun i s => s i) (fun i t => t i)) := by
  have h := R_isGreatest_minima P Q hprior
  exact le_antisymm (le_csSup ⟨_, h.2⟩ h.1) (csSup_le ⟨_, h.1⟩ h.2)

end QIS.Regret
