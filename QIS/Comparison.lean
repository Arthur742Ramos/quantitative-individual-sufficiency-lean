module

public import QIS.Game

/-! Quantitative comparison as the least ex-ante tolerance. The quantifiers over games,
source rules, a single exact target reproduction, players and private deviations are explicit. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Comparison

variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  [Fintype S] [Fintype T] {Old New : I → Type}
  [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (P : Information Ω S) (Q : Information Ω T)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

def sameOutcome {A : Type} [Fintype A] (σ : Ω → S → Law A) (τ : Ω → T → Law A) : Prop :=
  ∀ ω a, (∑ t, Q.weight ω t * τ ω t a) = ∑ s, P.weight ω s * σ ω s a

/-- The set of common accuracy levels for all finite games and all obedient source rules. -/
def operational : Set ℝ := {e | 0 ≤ e ∧
  ∀ (Act : I → Type) [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)] (G : Game I Ω Act)
    (σ : Ω → S → Law (∀ i, Act i)), G.Obedient o P σ →
    ∃ τ : Ω → T → Law (∀ i, Act i), sameOutcome P Q σ τ ∧
      ∀ i (d : New i → Act i → Act i), G.deviate n Q τ i d - G.follow Q τ i ≤ e}

/-- The free-kernel bound uses one coupling, and one separately chosen private kernel
for each player. -/
def free : Set ℝ := {e | 0 ≤ e ∧ ∃ C : Coupling P Q, ∃ g : (i : I) → Old i → Law (New i),
  ∀ i, Rows.distance (C.rows (o i) (n i)) (g i) ≤ e}

def posterior (fallback : Law (Ω × S)) : Set ℝ := {e | 0 ≤ e ∧ ∃ C : Coupling P Q,
  ∀ i, Rows.gap (C.rows (o i) (n i)) (C.rows_nonneg (o i) (n i)) fallback ≤ e}

def R : ℝ := sInf (operational P Q o n)
def eta : ℝ := sInf (free P Q o n)
def delta (fallback : Law (Ω × S)) : ℝ := sInf (posterior P Q o n fallback)

omit [Nonempty I] in
theorem free_to_operational : free P Q o n ⊆ operational P Q o n := by
  classical
  rintro e ⟨he,C,g,hg⟩
  refine ⟨he, ?_⟩
  intro Act _ _ G σ hσ
  let fa := point (fun j ↦ Classical.choice (inferInstance : Nonempty (Act j)))
  refine ⟨C.rule σ fa, C.rule_preserves_outcome σ fa, ?_⟩
  exact fun i d ↦ (G.transported_deviation o n C σ hσ fa i d (g i)).trans (hg i)

variable (ft : (i : I) → Law (New i)) (fx : Law (Ω × S))
include ft

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem posterior_to_free : posterior P Q o n fx ⊆ free P Q o n := by
  rintro e ⟨he,C,h⟩
  refine ⟨he,C,fun i ↦ Rows.canonical (C.rows (o i) (n i)) (C.rows_nonneg (o i) (n i)) (ft i),?_⟩
  intro i
  simpa only [Rows.gap_eq_canonical_distance _ _ fx (ft i)] using h i

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem twice_free {e : ℝ} (h : e ∈ free P Q o n) : 2*e ∈ posterior P Q o n fx := by
  obtain ⟨he,C,g,hg⟩ := h
  refine ⟨by positivity,C,?_⟩
  intro i
  exact (Rows.gap_le_twice_distance _ (C.rows_nonneg (o i) (n i)) fx (ft i) (g i)).trans
    (mul_le_mul_of_nonneg_left (hg i) (by norm_num))

omit [DecidableEq I] in
theorem free_nonempty (C : Coupling P Q) : (free P Q o n).Nonempty := by
  let g (i : I) (_ : Old i) := ft i
  let h (i : I) := Rows.distance (C.rows (o i) (n i)) (g i)
  exact ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty h), le_max_left ..,
    C,g, fun i ↦ (Finset.le_sup' h (Finset.mem_univ i)).trans (le_max_right ..)⟩

/-- The operational upper bound is stated for all games and all outcomes. Its statistical
companions compare the optimized quantities, including the lower factor on the statistical side. -/
theorem upper_and_statistical_bounds (C : Coupling P Q) :
    R P Q o n ≤ eta P Q o n ∧ eta P Q o n ≤ delta P Q o n fx ∧
      delta P Q o n fx / 2 ≤ eta P Q o n := by
  have hn := free_nonempty P Q o n ft C
  obtain ⟨e,he⟩ := hn
  have hp : (posterior P Q o n fx).Nonempty := ⟨2*e,twice_free P Q o n ft fx he⟩
  refine ⟨csInf_le_csInf ⟨0,fun _ h ↦ h.1⟩ ⟨e,he⟩ (free_to_operational P Q o n),
    csInf_le_csInf ⟨0,fun _ h ↦ h.1⟩ hp (posterior_to_free P Q o n ft fx),?_⟩
  apply le_csInf ⟨e,he⟩
  intro b hb
  have hd : delta P Q o n fx ≤ 2*b :=
    csInf_le (s := posterior P Q o n fx) ⟨0,fun _ h ↦ h.1⟩ (twice_free P Q o n ft fx hb)
  linarith

end QIS.Comparison
