module

public import QIS.Finite

/-! A finite affine scoring menu with a kink at every designated original posterior. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Scoring
variable {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X]

def eventMass (p : Law X) (b : Finset X) : ℝ := ∑ x ∈ b, p x

omit [DecidableEq X] in
lemma event_bounds (p : Law X) (b : Finset X) : eventMass p b ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun x _ ↦ p.nonneg x, ?_⟩
  calc
    eventMass p b ≤ ∑ x, p x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ b)
      (fun x _ _ ↦ p.nonneg x)
    _ = 1 := p.sum_one

def bestSet (q p : Law X) : Finset X := Finset.univ.filter (fun x ↦ p x < q x)

omit [DecidableEq X] in
lemma bestSet_value (q p : Law X) :
    eventMass q (bestSet q p) - eventMass p (bestSet q p) = tv q p := by
  unfold eventMass
  rw [← Finset.sum_sub_distrib]
  simpa only [bestSet, Finset.sum_filter] using
    positive_indicator_attains q.weight p.weight (q.sum_one.trans p.sum_one.symm)

lemma event_gap_le_tv (q p : Law X) (b : Finset X) :
    eventMass q b - eventMass p b ≤ tv q p := by
  have h := test_bound q.weight p.weight (fun x ↦ if x ∈ b then 1 else 0)
    (q.sum_one.trans p.sum_one.symm) (fun x ↦ by split <;> norm_num)
    (fun x ↦ by split <;> norm_num)
  simpa [eventMass, mul_ite, ← Finset.sum_filter] using h

def score (p : J → Law X) (b : J → Finset X) (x : X) : ℝ :=
  ∑ j, ((if x ∈ b j then 1 else 0) - eventMass (p j) (b j))

def meanScore (p : J → Law X) (b : J → Finset X) (q : Law X) : ℝ :=
  ∑ j, (eventMass q (b j) - eventMass (p j) (b j))

lemma expected_score (p : J → Law X) (b : J → Finset X) (q : Law X) :
    (∑ x, q x * score p b x) = meanScore p b q := by
  simp only [score, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold meanScore
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, show (∑ x, q x) = 1 from q.sum_one,
    mul_ite, eventMass]

def truthful [DecidableEq J] (p : J → Law X) (j k : J) : Finset X :=
  if k = j then ∅ else bestSet (p j) (p k)

theorem truthful_optimal [DecidableEq J] (p : J → Law X) (j : J) (b : J → Finset X) :
    meanScore p b (p j) ≤ meanScore p (truthful p j) (p j) := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases h : k = j
  · subst k; simp [truthful]
  · simpa [truthful, h, bestSet_value] using event_gap_le_tv (p j) (p k) (b k)

theorem separation [DecidableEq J] (p : J → Law X) (j : J) (q : Law X) :
    tv q (p j) ≤ meanScore p (fun k ↦ bestSet q (p k)) q - meanScore p (truthful p j) q := by
  unfold meanScore
  simp_rw [bestSet_value]
  rw [← Finset.sum_sub_distrib]
  have h (k : J) : 0 ≤ tv q (p k) - (eventMass q (truthful p j k) -
      eventMass (p k) (truthful p j k)) := sub_nonneg.mpr (event_gap_le_tv ..)
  simpa [truthful, eventMass] using Finset.single_le_sum (f := fun k ↦ tv q (p k) -
    (eventMass q (truthful p j k) - eventMass (p k) (truthful p j k)))
    (fun k _ ↦ h k) (Finset.mem_univ j)

theorem score_bounds (p : J → Law X) (b : J → Finset X) (x : X) :
    -(Fintype.card J : ℝ) ≤ score p b x ∧ score p b x ≤ Fintype.card J := by
  have h (k : J) := event_bounds (p k) (b k)
  constructor
  · calc
      -(Fintype.card J : ℝ) = ∑ _ : J, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by split <;> linarith [(h k).2]
  · calc
      _ ≤ ∑ _ : J, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by split <;> linarith [(h k).1]
      _ = (Fintype.card J : ℝ) := by simp

theorem normalized_bounds [Nonempty J] (p : J → Law X) (b : J → Finset X) (x : X) :
    (score p b x + Fintype.card J) / (2 * Fintype.card J) ∈ Set.Icc (0 : ℝ) 1 := by
  have hk : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨lo,hi⟩ := score_bounds p b x
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr; linarith

end QIS.Scoring
