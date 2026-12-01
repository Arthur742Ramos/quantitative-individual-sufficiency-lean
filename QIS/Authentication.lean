module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Private verification of recommended reports

A mediator samples a uniform table from reports to tags. The reporting player sees the
entry at the true report, while another player holds the table. This module counts the
accepted tables at each observation and derives obedience for bounded decision payoffs.
-/

@[expose] public section

namespace QIS.Authentication

open Finset

variable {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}

/-- Uniformly sampled tables consistent with the tag observed at the true report. -/
def tableFiber (r : R) (c : Fin n) : Finset (R → Fin n) :=
  univ.filter fun K => K r = c

theorem tableFiber_nonempty (r : R) (c : Fin n) : (tableFiber r c).Nonempty :=
  ⟨fun _ => c, by simp [tableFiber]⟩

/-- Conditioning on one true entry leaves exactly one of every `n` tables accepting
any fixed tag at a different report. This identity is in natural numbers. -/
theorem card_other_entry (r r' : R) (hr : r' ≠ r) (c c' : Fin n) :
    n * ((tableFiber r c).filter fun K => K r' = c').card = (tableFiber r c).card := by
  let choices : R → Finset (Fin n) := Function.update (fun _ => univ) r {c}
  have hchoices : Fintype.piFinset choices = tableFiber r c := by
    simpa [choices, tableFiber] using
      (Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
        (fun _ : R => (univ : Finset (Fin n))) r (mem_univ c))
  have hother : choices r' = univ := Function.update_of_ne hr ..
  rw [← hchoices, Fintype.card_filter_piFinset_eq_of_mem choices r' (by simp [hother]),
    Fintype.card_piFinset]
  simpa [hother] using
    (univ.mul_prod_erase (fun a : R => (choices a).card) (mem_univ r'))

/-- Acceptance probability under the uniform conditional law on the observed fiber. -/
noncomputable def acceptance (r : R) (c : Fin n) (r' : R) (c' : Fin n) : ℝ :=
  (((tableFiber r c).filter fun K => K r' = c').card : ℝ) / (tableFiber r c).card

theorem acceptance_other (r r' : R) (hr : r' ≠ r) (c c' : Fin n) :
    acceptance r c r' c' = 1 / (n : ℝ) := by
  have hf : ((tableFiber r c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tableFiber_nonempty r c).card_pos.ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt c.isLt).ne'
  unfold acceptance
  apply (div_eq_div_iff hf hn).mpr
  simpa [mul_comm] using
    (congrArg (fun m : ℕ => (m : ℝ)) (card_other_entry r r' hr c c'))

theorem acceptance_own (r : R) (c c' : Fin n) :
    acceptance r c r c' = if c' = c then 1 else 0 := by
  by_cases hc : c' = c
  · subst c'
    have hf : ((tableFiber r c).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (tableFiber_nonempty r c).card_pos.ne'
    have heq : (tableFiber r c).filter (fun K => K r = c) = tableFiber r c := by
      ext K
      simp [tableFiber]
    simp [acceptance, heq, hf]
  · have hempty : (tableFiber r c).filter (fun K => K r = c') = ∅ := by
      ext K
      simp only [tableFiber, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h, h'⟩
      exact hc (h'.symm.trans h)
    simp [acceptance, hempty, hc]

/-- The report and tag may respond to the observed genuine tag and any fixed independent
foreign context. A false claim still succeeds with probability exactly `1 / n`. -/
theorem adaptive_forgery {H : Type*} (r : R) (c : Fin n) (h : H)
    (claim : Fin n → H → R) (guess : Fin n → H → Fin n) (hfalse : claim c h ≠ r) :
    acceptance r c (claim c h) (guess c h) = 1 / (n : ℝ) :=
  acceptance_other r (claim c h) hfalse c (guess c h)

variable {X Z : Type*} [Fintype X]

/-- The product of the posterior on payoff-relevant data and the uniform table fiber is
the player's conditional experiment given the true report, observed tag and foreign tables. -/
noncomputable def conditionalPayoff (p : X → ℝ) (v : X → R → Z → ℝ)
    (r : R) (c : Fin n) (r' : R) (c' : Fin n) (z : Z) : ℝ :=
  ∑ x, p x * ((∑ K ∈ tableFiber r c, if K r' = c' then v x r' z else 0) /
    (tableFiber r c).card)

theorem conditionalPayoff_eq (p : X → ℝ) (v : X → R → Z → ℝ)
    (r : R) (c : Fin n) (r' : R) (c' : Fin n) (z : Z) :
    conditionalPayoff p v r c r' c' z =
      acceptance r c r' c' * ∑ x, p x * v x r' z := by
  unfold conditionalPayoff acceptance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

/-- Local obedience of an authenticated decision. The truthful decision maximizes expected
payoff at the true report, and that maximum covers the cost of guessing one unseen entry.
The inequality compares the actual conditional finite averages for all unilateral actions. -/
theorem source_obedience (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    (v : X → R → Z → ℝ) (hv : ∀ x r z, v x r z ≤ 1)
    (r : R) (c : Fin n) (z₀ : Z)
    (hbest : ∀ z, ∑ x, p x * v x r z ≤ ∑ x, p x * v x r z₀)
    (hfloor : 1 / (n : ℝ) ≤ ∑ x, p x * v x r z₀)
    (r' : R) (c' : Fin n) (z : Z) :
    conditionalPayoff p v r c r' c' z ≤ conditionalPayoff p v r c r c z₀ := by
  have ha : acceptance r c r c = 1 := by simp [acceptance_own]
  have hchance : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
  rw [conditionalPayoff_eq, conditionalPayoff_eq, ha, one_mul]
  by_cases hr : r' = r
  · subst r'
    rw [acceptance_own]
    by_cases hc : c' = c
    · simpa [hc] using hbest z
    · simpa [hc] using hchance.trans hfloor
  · rw [acceptance_other r r' hr]
    have hvalue : ∑ x, p x * v x r' z ≤ 1 := by
      calc
        ∑ x, p x * v x r' z ≤ ∑ x, p x * 1 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hv x r' z) (hp x)
        _ = 1 := by simpa using hpsum
    exact (mul_le_of_le_one_right hchance hvalue).trans hfloor

/-- One finite alphabet suffices for every positive truthful value on a finite family
of supported rows. Rows may include a player index as well as an original report. -/
theorem exists_tag_count {Row : Type*} [Fintype Row] [Nonempty Row]
    (b : Row → ℝ) (hb : ∀ r, 0 < b r) :
    ∃ n : ℕ, 0 < n ∧ ∀ r, 1 / (n : ℝ) ≤ b r := by
  obtain ⟨r, _, hmin⟩ := univ.exists_min_image b univ_nonempty
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hb r)
  exact ⟨m + 1, Nat.succ_pos _, fun r' => by
    simpa using hm.le.trans (hmin r' (mem_univ r'))⟩

/-- A zero-valued nonnegative test row may be replaced by a positive constant without
changing its net contribution for any coupling with the prescribed marginal. -/
theorem constant_replacement_of_zero_row [Fintype Z] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (m : X → Z → ℝ) (hm : ∀ x z, 0 ≤ m x z) (hmarg : ∀ x, ∑ z, m x z = p x)
    (v : X → Z → ℝ) (hv : ∀ x z, 0 ≤ v x z) (hzero : ∀ z, ∑ x, p x * v x z = 0)
    (c : ℝ) :
    (∑ x, ∑ z, m x z * v x z) = (∑ x, ∑ z, m x z * c) - ∑ x, p x * c := by
  simp_rw [← Finset.sum_mul, hmarg, sub_self]
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro z _
  by_cases hx : p x = 0
  · have hz : m x z = 0 := (sum_eq_zero_iff_of_nonneg (fun z _ => hm x z)).mp
      ((hmarg x).trans hx) z (mem_univ z)
    rw [hz, zero_mul]
  · have hz : p x * v x z = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hp x) (hv x z))).mp
        (hzero z) x (mem_univ x)
    rw [(mul_eq_zero.mp hz).resolve_left hx, mul_zero]

/-- The part of the action that enters the reporting player's own payoff. Tables held
for other players are carried unchanged by the decision switch. -/
structure TaggedDecision (R Z : Type*) (n : ℕ) where
  report : R
  tag : Fin n
  decision : Z

/-- A player can take this deviation using only its own target signal and recommendation. -/
def switchDecision (t : Z) (a : TaggedDecision R Z n) : TaggedDecision R Z n :=
  { a with decision := t }

/-- The verifier table comes from a fixed opponent's action. -/
noncomputable def taggedPayoff (K : R → Fin n) (v : R → Z → ℝ) (a : TaggedDecision R Z n) : ℝ :=
  if K a.report = a.tag then v a.report a.decision else 0

private theorem sum_tableFiber (r : R) (f : (R → Fin n) → ℝ) :
    (∑ c, ∑ K ∈ tableFiber r c, f K) = ∑ K, f K := by
  simp_rw [tableFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem fiber_payoff (p : X → ℝ) (v : X → R → Z → ℝ)
    (r : R) (c : Fin n) (action : Fin n → TaggedDecision R Z n) :
    (∑ K ∈ tableFiber r c, ∑ x, p x * taggedPayoff K (v x) (action (K r))) =
      (tableFiber r c).card * conditionalPayoff p v r c (action c).report
        (action c).tag (action c).decision := by
  have hf : ((tableFiber r c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tableFiber_nonempty r c).card_pos.ne'
  calc
    _ = ∑ K ∈ tableFiber r c, ∑ x, p x * taggedPayoff K (v x) (action c) := by
      apply sum_congr rfl
      intro K hK
      rw [(mem_filter.mp hK).2]
    _ = _ := by
      rw [sum_comm]
      unfold conditionalPayoff
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, mul_left_comm, mul_div_cancel₀ _ hf]
      rfl

/-- Averaging the actual uniform private table before its genuine tag is revealed preserves
obedience for every adaptive decision rule. Fixing the independent foreign observation
`h` allows the entire private recommendation (including any verifier tables received)
to enter the deviation. Only rows with positive source probability need this comparison. -/
theorem source_obedience_uniform {H : Type*} [NeZero n] (h : H)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    (v : X → R → Z → ℝ) (hv : ∀ x r z, v x r z ≤ 1)
    (r : R) (z₀ : Z)
    (hbest : ∀ z, ∑ x, p x * v x r z ≤ ∑ x, p x * v x r z₀)
    (hfloor : 1 / (n : ℝ) ≤ ∑ x, p x * v x r z₀)
    (d : R → Fin n → H → TaggedDecision R Z n) :
    (∑ K : R → Fin n, ∑ x, p x * taggedPayoff K (v x) (d r (K r) h)) /
        Fintype.card (R → Fin n) ≤
      (∑ K : R → Fin n, ∑ x, p x * taggedPayoff K (v x) ⟨r, K r, z₀⟩) /
        Fintype.card (R → Fin n) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_tableFiber r, ← sum_tableFiber r (fun K =>
    ∑ x, p x * taggedPayoff K (v x) ⟨r, K r, z₀⟩)]
  apply sum_le_sum
  intro c _
  rw [fiber_payoff p v r c (fun t => d r t h),
    fiber_payoff p v r c (fun t => ⟨r, t, z₀⟩)]
  exact mul_le_mul_of_nonneg_left
    (source_obedience p hp hpsum v hv r c z₀ hbest hfloor
      (d r c h).report (d r c h).tag (d r c h).decision) (Nat.cast_nonneg _)

omit [Fintype R] [DecidableEq R] in
/-- Exact reproduction retains all positive-mass valid tags. The actual private decision
switch against any such target law realizes the dual test minus the original baseline.
Here `E` indexes payoff states with the entire recommended profile, and `t` is only
the deviator's own target signal. No validity hypothesis is imposed on source-null rows. -/
theorem target_switch_gain {E : Type*} [Fintype E] [Fintype Z]
    (source : E → ℝ) (target : E → Z → ℝ) (htarget : ∀ e t, 0 ≤ target e t)
    (hmarg : ∀ e, ∑ t, target e t = source e)
    (K : E → R → Fin n) (rec : E → TaggedDecision R Z n)
    (hvalid : ∀ e, source e ≠ 0 → K e (rec e).report = (rec e).tag)
    (v : E → R → Z → ℝ) :
    (∑ e, ∑ t, target e t *
      (taggedPayoff (K e) (v e) (switchDecision t (rec e)) -
       taggedPayoff (K e) (v e) (rec e))) =
      (∑ e, ∑ t, target e t * v e (rec e).report t) -
      ∑ e, source e * v e (rec e).report (rec e).decision := by
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : source e = 0
  · have hrow : ∀ t, target e t = 0 := fun t =>
      (sum_eq_zero_iff_of_nonneg (fun t _ => htarget e t)).mp
        ((hmarg e).trans he) t (mem_univ t)
    simp [hrow, he]
  · simp only [taggedPayoff, switchDecision, hvalid e he, ↓reduceIte, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hmarg e]

/-- A distribution on players supplies a lower certificate for maximum regret, even for
heterogeneous player-specific deviation sets. The chosen switch may differ by player. -/
theorem weighted_switch_le_regret {I : Type*} [Fintype I] [Nonempty I] {D : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hwone : ∑ i, w i = 1)
    (gain : ∀ i, D i → ℝ) (d : ∀ i, D i) :
    (∑ i, w i * gain i (d i)) ≤
      univ.sup' univ_nonempty (fun i => univ.sup' univ_nonempty (gain i)) := by
  let M := univ.sup' univ_nonempty (fun i => univ.sup' univ_nonempty (gain i))
  have hgain (i : I) : gain i (d i) ≤ M :=
    (le_sup' (s := univ) (gain i) (mem_univ (d i))).trans
      (le_sup' (s := univ) (fun j => univ.sup' univ_nonempty (gain j)) (mem_univ i))
  calc
    (∑ i, w i * gain i (d i)) ≤ ∑ i, w i * M :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgain i) (hw i)
    _ = M := by rw [← Finset.sum_mul, hwone, one_mul]

end QIS.Authentication
