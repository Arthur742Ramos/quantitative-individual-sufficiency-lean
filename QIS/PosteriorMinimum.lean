module

public import QIS.Duality

/-!
# Attainment of the posterior discrepancy

The old posterior is fixed by the source structure. Multiplying by each new observation's
mass cancels its conditional denominator and gives a continuous objective on the compact
coupling polytope, including its boundary.
-/

@[expose] public noncomputable section

namespace QIS.PosteriorMinimum

open Finset

variable {Ω S T R Z : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype R] [Fintype Z]

private def cell (c : Ω × S × T → ℝ) (o : S → R) (n : T → Z)
    (r : R) (z : Z) (x : Ω × S) : ℝ := by
  classical
  exact if o x.2 = r then ∑ t, if n t = z then c (x.1, x.2, t) else 0 else 0

private def oldPosterior (P : Information Ω S) (o : S → R) (f : Law (Ω × S)) (r : R) :
    Law (Ω × S) := by
  classical
  exact conditional (fun x => if o x.2 = r then P.weight x.1 x.2 else 0)
    (fun x => by split <;> first | apply P.nonneg | rfl) f

private def cost (P : Information Ω S) (o : S → R) (n : T → Z) (f : Law (Ω × S))
    (c : Ω × S × T → ℝ) : ℝ :=
  ∑ r, ∑ z, tv (cell c o n r z) (fun x => mass (cell c o n r z) * oldPosterior P o f r x)

/-- The observation-mass-weighted expression is a sum of total variations of
unnormalized joint rows against affine functions of those rows. -/
private theorem gap_eq_cost {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : S → R) (n : T → Z) (f : Law (Ω × S)) :
    Rows.gap (C.rows o n) (C.rows_nonneg o n) f =
      cost P o n f (fun y => C.weight y.1 y.2.1 y.2.2) := by
  classical
  let m := C.rows o n
  have hcond (r) : conditional (Rows.old m r) (Rows.old_nonneg m (C.rows_nonneg o n) r) f =
      oldPosterior P o f r := by
    have ho : Rows.old m r = fun x => if o x.2 = r then P.weight x.1 x.2 else 0 :=
      funext (C.old_rows o n r)
    simp only [oldPosterior, ho]
  unfold Rows.gap cost
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro z _
  have hn : 0 ≤ mass (m r z) := sum_nonneg fun x _ => C.rows_nonneg o n r z x
  change mass (m r z) *
      tv (conditional (m r z) _ f) (conditional (Rows.old m r) _ f) =
      tv (m r z) (fun x => mass (m r z) * oldPosterior P o f r x)
  rw [hcond, ← tv_scale _ _ hn]
  congr 1
  exact funext (mass_mul_conditional (m r z) (C.rows_nonneg o n r z) f)

omit [Fintype Ω] [Fintype S] [Fintype R] [Fintype Z] in
private theorem continuous_cell (o : S → R) (n : T → Z) (r : R) (z : Z) (x : Ω × S) :
    Continuous (fun c : Ω × S × T → ℝ => cell c o n r z x) := by
  classical
  by_cases hr : o x.2 = r
  · simp only [cell, hr, ↓reduceIte]
    apply continuous_finsetSum
    intro t _
    by_cases ht : n t = z <;> simp [ht] <;> fun_prop
  · simp only [cell, hr, ↓reduceIte]
    exact continuous_const

private theorem continuous_cost (P : Information Ω S) (o : S → R) (n : T → Z) (f : Law (Ω × S)) :
    Continuous (cost P o n f) := by
  have hmass (r z) : Continuous (fun c : Ω × S × T → ℝ => mass (cell c o n r z)) :=
    continuous_finsetSum _ fun x _ => continuous_cell o n r z x
  unfold cost tv
  apply continuous_finsetSum
  intro r _
  apply continuous_finsetSum
  intro z _
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact ((continuous_cell o n r z x).sub ((hmass r z).mul continuous_const)).abs

private def feasible (P : Information Ω S) (Q : Information Ω T) : Set (Ω × S × T → ℝ) :=
  {c | c ∈ Duality.weightSimplex (Ω × S × T) ∧
    (∀ ω s, ∑ t, c (ω,s,t) = P.weight ω s) ∧ ∀ ω t, ∑ s, c (ω,s,t) = Q.weight ω t}

private theorem feasible_compact (P : Information Ω S) (Q : Information Ω T) :
    IsCompact (feasible P Q) := by
  have hleft : IsClosed {c : Ω × S × T → ℝ | ∀ ω s, ∑ t, c (ω,s,t) = P.weight ω s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ω => isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const
  have hright : IsClosed {c : Ω × S × T → ℝ | ∀ ω t, ∑ s, c (ω,s,t) = Q.weight ω t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ω => isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const
  exact Duality.isCompact_weightSimplex.inter_right (hleft.inter hright)

private theorem table_feasible {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q) :
    (fun y : Ω × S × T => C.weight y.1 y.2.1 y.2.2) ∈ feasible P Q :=
  ⟨⟨fun _ => C.nonneg .., by simp only [Fintype.sum_prod_type, C.left, P.total]⟩,
    C.left, C.right⟩

variable {I : Type} [Fintype I] [Nonempty I] {Old New : I → Type}
  [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]

/-- Greatest player's posterior discrepancy at a single common coupling. -/
def maximum {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (f : Law (Ω × S)) : ℝ :=
  univ.sup' univ_nonempty fun i => Rows.gap (C.rows (o i) (n i)) (C.rows_nonneg (o i) (n i)) f

private theorem maximum_feasible {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (f : Law (Ω × S)) :
    maximum C o n f ∈ Comparison.posterior P Q o n f := by
  let g (i : I) := Rows.gap (C.rows (o i) (n i)) (C.rows_nonneg (o i) (n i)) f
  have lower (i : I) : 0 ≤ g i := by
    rw [show g i = cost P (o i) (n i) f (fun y => C.weight y.1 y.2.1 y.2.2) from gap_eq_cost ..]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => tv_nonneg ..
  have bound (i : I) : g i ≤ maximum C o n f := le_sup' (s := univ) g (mem_univ i)
  exact ⟨(lower (Classical.arbitrary I)).trans (bound _), C, bound⟩

/-- One feasible coupling attains `Comparison.delta` for the given normalized fallback.
The second conjunct identifies its optimality over all common couplings. -/
theorem delta_minimizer (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (f : Law (Ω × S))
    (seed : Coupling P Q) :
    ∃ C : Coupling P Q, Comparison.delta P Q o n f = maximum C o n f ∧
      ∀ C' : Coupling P Q, maximum C o n f ≤ maximum C' o n f := by
  let obj (c : Ω × S × T → ℝ) := univ.sup' univ_nonempty fun i => cost P (o i) (n i) f c
  have hc : Continuous obj := Continuous.finset_sup'_apply univ_nonempty
    (fun i _ => continuous_cost P (o i) (n i) f)
  obtain ⟨w, hw, hmin⟩ := (feasible_compact P Q).exists_isMinOn
    ⟨_, table_feasible seed⟩ hc.continuousOn
  let C : Coupling P Q := ⟨fun ω s t => w (ω,s,t), fun ω s t => hw.1.1 (ω,s,t), hw.2.1, hw.2.2⟩
  have heval (B : Coupling P Q) :
      maximum B o n f = obj (fun y => B.weight y.1 y.2.1 y.2.2) := by
    simp only [maximum, obj, gap_eq_cost]
  have hle (C' : Coupling P Q) : maximum C o n f ≤ maximum C' o n f := by
    rw [heval C, heval C']
    exact hmin (table_feasible C')
  have hfeas := maximum_feasible C o n f
  refine ⟨C, le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hfeas) ?_, hle⟩
  apply le_csInf ⟨_, hfeas⟩
  rintro e ⟨_, B, he⟩
  exact (hle B).trans (sup'_le _ _ fun i _ => he i)

/-- The least posterior-discrepancy tolerance itself admits a common coupling. -/
theorem delta_feasible (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (f : Law (Ω × S))
    (seed : Coupling P Q) : Comparison.delta P Q o n f ∈ Comparison.posterior P Q o n f := by
  obtain ⟨C, he, _⟩ := delta_minimizer P Q o n f seed
  exact he ▸ maximum_feasible C o n f

private theorem maximum_null_invariant {P : Information Ω S} {Q : Information Ω T}
    (C : Coupling P Q) (o : (i : I) → S → Old i) (n : (i : I) → T → New i)
    (f f' : Law (Ω × S)) (ft : (i : I) → Law (New i)) :
    maximum C o n f = maximum C o n f' := by
  have h (i : I) := Rows.gap_independent_of_null_choice (C.rows (o i) (n i))
    (C.rows_nonneg (o i) (n i)) f f' (ft i)
  simp only [maximum, h]

/-- The coupling can be chosen once before the normalized null-fiber fallback is chosen. -/
theorem one_minimizer_all_fallbacks (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (seed : Coupling P Q) :
    ∃ C : Coupling P Q, ∀ f : Law (Ω × S), Comparison.delta P Q o n f = maximum C o n f := by
  let f₀ : Law (Ω × S) := ⟨fun x => P.weight x.1 x.2, fun x => P.nonneg x.1 x.2,
    by simp only [mass, Fintype.sum_prod_type, P.total]⟩
  have hn : Nonempty T := by
    by_contra h
    have : IsEmpty T := ⟨fun t => h ⟨t⟩⟩
    have hQ := Q.total
    simp at hQ
  let ft (i : I) := point (n i (Classical.choice hn))
  obtain ⟨C, _, hmin⟩ := delta_minimizer P Q o n f₀ seed
  refine ⟨C, fun f => ?_⟩
  obtain ⟨B, hb, hopt⟩ := delta_minimizer P Q o n f seed
  rw [hb]
  exact le_antisymm (hopt C) ((maximum_null_invariant C o n f f₀ ft).le.trans
    ((hmin B).trans (maximum_null_invariant B o n f₀ f ft).le))

end QIS.PosteriorMinimum
