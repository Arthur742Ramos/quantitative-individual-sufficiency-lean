module

public import QIS.Separation
public import QIS.SingleAgent

/-! The operational equality and its dimension-independent two-sided bound for all finite
nonempty player sets. The information structures have the same prior and actual heterogeneous
private signal profiles. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS

variable {I Ω : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
  (prior : P.prior = Q.prior)

include prior

/-- Exact quantitative comparison. A single statistical coupling and one free private
kernel per player determine the worst exact-outcome reproduction cost across all finite
games, all obedient source rules, every player, and every own-signal/advice response. -/
theorem operational_eq_statistical :
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) =
      Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i) := by
  classical
  let o (i : I) (s : (j:I) → S j) := s i
  let n (i : I) (t : (j:I) → T j) := t i
  let C := independentCoupling P Q prior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  have hf := Comparison.free_nonempty P Q o n ft C
  apply le_antisymm (csInf_le_csInf ⟨0,fun _ h ↦ h.1⟩ hf (Comparison.free_to_operational P Q o n))
  rcases subsingleton_or_nontrivial I with h | h
  · exact SingleAgent.eta_le_R P Q prior
  · choose ver hne using (fun i : I ↦ exists_ne i)
    exact Elicitation.eta_le_R P Q C ft ver hne

/-- With total variation equal to half the L¹ distance and payoffs in [0,1], the
operational cost lies between one half and one times the posterior discrepancy. -/
theorem quantitative_individual_sufficiency (fallback : Law (Ω × ((i : I) → S i))) :
    Comparison.delta P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback / 2 ≤
        Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∧
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ≤
        Comparison.delta P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback := by
  classical
  let C := independentCoupling P Q prior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  have h := Comparison.upper_and_statistical_bounds P Q (fun i s ↦ s i) (fun i t ↦ t i) ft fallback C
  rw [operational_eq_statistical P Q prior]
  exact ⟨h.2.2,h.2.1⟩

/-- The statistical minimum is feasible. Consequently the sharp common bound itself works
for all original outcomes. -/
theorem sharp_tolerance_feasible :
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∈
      Comparison.operational P Q (fun i s ↦ s i) (fun i t ↦ t i) := by
  classical
  let o (i : I) (s : (j:I) → S j) := s i
  let n (i : I) (t : (j:I) → T j) := t i
  let C := independentCoupling P Q prior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  obtain ⟨B,g,h⟩ := Duality.eta_minimizer P Q o n C ft
  let k := Duality.informationResidual P o n (B.weight,fun j r ↦ (g j r).weight)
  have hi (i : I) : tv (k i) 0 ≤ Duality.maxTV k :=
    Finset.le_sup' (s := Finset.univ) (fun j ↦ tv (k j) 0) (Finset.mem_univ i)
  rw [operational_eq_statistical P Q prior]
  apply Comparison.free_to_operational P Q o n
  rw [h]
  exact ⟨(tv_nonneg (k (Classical.arbitrary I)) 0).trans (hi _),B,g,fun i ↦
    (Duality.rows_distance_eq_residual B o n g i).le.trans (hi i)⟩

/-- Zero operational cost is equivalent to a common individually sufficient coupling.
The factorization is an identity of joint masses and includes every prior-null row. -/
theorem zero_iff_individually_sufficient :
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) = 0 ↔
      ∃ C : Coupling P Q, ∃ g : (i : I) → S i → Law (T i),
        ∀ i y, Duality.informationResidual P (fun j s ↦ s j) (fun j t ↦ t j)
          (C.weight,fun j r ↦ (g j r).weight) i y = 0 := by
  classical
  let o (i : I) (s : (j:I) → S j) := s i
  let n (i : I) (t : (j:I) → T j) := t i
  let seed := independentCoupling P Q prior (point (fun i ↦ Classical.choice (inferInstance : Nonempty (T i))))
  let ft (i : I) := point (Classical.choice (inferInstance : Nonempty (T i)))
  rw [operational_eq_statistical P Q prior]
  constructor
  · intro h0
    obtain ⟨C,g,h⟩ := Duality.eta_minimizer P Q o n seed ft
    let k := Duality.informationResidual P o n (C.weight,fun j r ↦ (g j r).weight)
    refine ⟨C,g,?_⟩
    intro i y
    have hi : tv (k i) 0 ≤ Duality.maxTV k :=
      Finset.le_sup' (s := Finset.univ) (fun j ↦ tv (k j) 0) (Finset.mem_univ i)
    have hz : tv (k i) 0 = 0 := le_antisymm (hi.trans (h.symm.trans h0).le) (tv_nonneg ..)
    have ht : (∑ x, |k i x|) = 0 := by
      simp only [tv,Pi.zero_apply,sub_zero,div_eq_zero_iff, OfNat.ofNat_ne_zero,or_false] at hz
      exact hz
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg (k i x))).mp ht y (Finset.mem_univ y))
  · rintro ⟨C,g,h⟩
    have hf : (0:ℝ) ∈ Comparison.free P Q o n := by
      refine ⟨le_rfl,C,g,?_⟩
      intro i
      rw [Duality.rows_distance_eq_residual C o n g i]
      simp [tv,o,n,h]
    exact le_antisymm (csInf_le ⟨0,fun _ hy ↦ hy.1⟩ hf)
      (le_csInf ⟨0,hf⟩ (fun _ hy ↦ hy.1))

end QIS
