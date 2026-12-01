module

public import QIS.IndependentProduct.Projection
public import QIS.Curves

/-! Sharp two-sided product bounds for the release's operational exact-outcome regret. -/
@[expose] public noncomputable section
open scoped BigOperators
open Finset
namespace QIS.IndependentProduct

section Optimum
variable {I W S T : Type} [Fintype I] [Nonempty I] [Fintype W] [Fintype S] [Fintype T]
  {O N : I → Type} [∀ i, Fintype (O i)] [∀ i, Fintype (N i)]
  {P : Information W S} {Q : Information W T}
  (o : (i : I) → S → O i) (n : (i : I) → T → N i)

theorem optimal_rows (seed : Coupling P Q) (fallback : (i : I) → Law (N i)) :
    ∃ C : Coupling P Q, ∃ g : (i : I) → O i → Law (N i), ∀ i,
      Rows.distance (C.rows (o i) (n i)) (g i) ≤ Comparison.eta P Q o n := by
  obtain ⟨C,g,h⟩ := Duality.eta_minimizer P Q o n seed fallback
  refine ⟨C,g,fun i ↦ ?_⟩
  rw [h,Duality.rows_distance_eq_residual C o n g i]
  let k := Duality.informationResidual P o n (C.weight,fun j r ↦ (g j r).weight)
  exact le_sup' (s := univ) (fun j ↦ tv (k j) 0) (mem_univ i)

omit [Fintype I] [Nonempty I] in
theorem eta_le_feasible {v : ℝ} (hv : 0 ≤ v) (C : Coupling P Q)
    (g : (i : I) → O i → Law (N i)) (h : ∀ i, Rows.distance (C.rows (o i) (n i)) (g i) ≤ v) :
    Comparison.eta P Q o n ≤ v :=
  csInf_le (s := Comparison.free P Q o n) ⟨0,fun _ hm ↦ hm.1⟩ ⟨hv,C,g,h⟩

omit [Fintype I] [Nonempty I] in
theorem eta_le_one (C : Coupling P Q) (fallback : (i : I) → Law (N i)) :
    Comparison.eta P Q o n ≤ 1 := by
  apply eta_le_feasible o n zero_le_one C (fun i _ ↦ fallback i)
  intro i; rw [rows_eq_dist]; exact dist_le_one ..

theorem eta_nonneg (C : Coupling P Q) (fallback : (i : I) → Law (N i)) :
    0 ≤ Comparison.eta P Q o n := le_csInf (Comparison.free_nonempty P Q o n fallback C) (fun _ h ↦ h.1)

end Optimum

section Statistical
variable {I W₁ W₂ S₁ S₂ T₁ T₂ S T : Type} [Fintype I] [Nonempty I]
  [Fintype W₁] [Fintype W₂] [Fintype S₁] [Fintype S₂] [Fintype T₁] [Fintype T₂]
  [Fintype S] [Fintype T] (e : S ≃ S₁ × S₂) (l : T ≃ T₁ × T₂)
  {P₁ : Information W₁ S₁} {Q₁ : Information W₁ T₁}
  {P₂ : Information W₂ S₂} {Q₂ : Information W₂ T₂}
  {O₁ O₂ N₁ N₂ : I → Type} [∀ i, Fintype (O₁ i)] [∀ i, Fintype (O₂ i)]
  [∀ i, Fintype (N₁ i)] [∀ i, Fintype (N₂ i)]
  (o₁ : (i : I) → S₁ → O₁ i) (o₂ : (i : I) → S₂ → O₂ i)
  (n₁ : (i : I) → T₁ → N₁ i) (n₂ : (i : I) → T₂ → N₂ i)

theorem eta_product_bounds (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂)
    (f₁ : (i : I) → Law (N₁ i)) (f₂ : (i : I) → Law (N₂ i)) :
    let a := Comparison.eta P₁ Q₁ o₁ n₁
    let b := Comparison.eta P₂ Q₂ o₂ n₂
    let c := Comparison.eta (information e P₁ P₂) (information l Q₁ Q₂)
      (fun i ↦ both e (o₁ i) (o₂ i)) (fun i ↦ both l (n₁ i) (n₂ i))
    max a b ≤ c ∧ c ≤ 1 - (1-a)*(1-b) := by
  dsimp only
  let o := fun i ↦ both e (o₁ i) (o₂ i)
  let n := fun i ↦ both l (n₁ i) (n₂ i)
  let C := productCoupling e l C₁ C₂
  let f := fun i ↦ pair (f₁ i) (f₂ i)
  constructor
  · obtain ⟨D,g,hg⟩ := optimal_rows o n C f
    have hz := eta_nonneg o n C f
    exact max_le (eta_le_feasible o₁ n₁ hz (leftCoupling e l D) _
      (fun i ↦ (left_player_bound e l D (o₁ i) (o₂ i) (n₁ i) (n₂ i) (g i)).trans (hg i)))
      (eta_le_feasible o₂ n₂ hz (rightCoupling e l D) _
      (fun i ↦ (right_player_bound e l D (o₁ i) (o₂ i) (n₁ i) (n₂ i) (g i)).trans (hg i)))
  · obtain ⟨D₁,g₁,h₁⟩ := optimal_rows o₁ n₁ C₁ f₁
    obtain ⟨D₂,g₂,h₂⟩ := optimal_rows o₂ n₂ C₂ f₂
    have a := eta_nonneg o₁ n₁ C₁ f₁
    have b := eta_nonneg o₂ n₂ C₂ f₂
    have A := eta_le_one o₁ n₁ C₁ f₁
    have B := eta_le_one o₂ n₂ C₂ f₂
    refine eta_le_feasible o n ?_ (productCoupling e l D₁ D₂) (fun i ↦ kernelProduct (g₁ i) (g₂ i)) ?_
    · have h := mul_le_mul (sub_le_self 1 a) (sub_le_self 1 b) (sub_nonneg.mpr B) zero_le_one
      exact sub_nonneg.mpr (by simpa only [one_mul] using h)
    · intro i
      refine (product_player_bound e l (o₁ i) (o₂ i) (n₁ i) (n₂ i) D₁ D₂ (g₁ i) (g₂ i)).trans ?_
      apply sub_le_sub_left
      exact mul_le_mul (by linarith [h₁ i]) (by linarith [h₂ i]) (sub_nonneg.mpr B)
        (by linarith [h₁ i])

end Statistical

section Profiles
variable {I W W₁ W₂ : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype W] [Fintype W₁] [Fintype W₂]
  {S₁ S₂ T₁ T₂ : I → Type} [∀ i, Fintype (S₁ i)] [∀ i, Fintype (S₂ i)]
  [∀ i, Fintype (T₁ i)] [∀ i, Fintype (T₂ i)] [∀ i, Nonempty (S₁ i)] [∀ i, Nonempty (S₂ i)]
  [∀ i, Nonempty (T₁ i)] [∀ i, Nonempty (T₂ i)]

/-- Regroup a heterogeneous profile of pairs by factor. -/
def profiles (A B : I → Type) : ((i : I) → A i × B i) ≃ ((i : I) → A i) × ((i : I) → B i) where
  toFun s := (fun i ↦ (s i).1,fun i ↦ (s i).2)
  invFun s i := (s.1 i,s.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev productInfo (P : Information W₁ ((i : I) → S₁ i)) (Q : Information W₂ ((i : I) → S₂ i)) :=
  information (profiles S₁ S₂) P Q

abbrev value {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (P : Information W ((i : I) → A i)) (Q : Information W ((i : I) → B i)) :=
  Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)

private theorem samePrior {A B : Type} [Fintype A] [Fintype B] {P : Information W A}
    {Q : Information W B} (C : Coupling P Q) : P.prior = Q.prior := by
  funext w
  simp only [Information.prior, mass, ← C.left, ← C.right]
  exact sum_comm

variable (P₁ : Information W₁ ((i : I) → S₁ i)) (Q₁ : Information W₁ ((i : I) → T₁ i))
  (P₂ : Information W₂ ((i : I) → S₂ i)) (Q₂ : Information W₂ ((i : I) → T₂ i))

/-- Independent factors on the same players, with unrestricted finite product games. -/
theorem operational_product_bounds (h₁ : P₁.prior = Q₁.prior) (h₂ : P₂.prior = Q₂.prior) :
    let r₁ := value P₁ Q₁
    let r₂ := value P₂ Q₂
    let r := value (productInfo P₁ P₂) (productInfo Q₁ Q₂)
    max r₁ r₂ ≤ r ∧ r ≤ 1 - (1-r₁)*(1-r₂) := by
  classical
  let C₁ := independentCoupling P₁ Q₁ h₁ (point (Classical.arbitrary _))
  let C₂ := independentCoupling P₂ Q₂ h₂ (point (Classical.arbitrary _))
  let D := productCoupling (profiles S₁ S₂) (profiles T₁ T₂) C₁ C₂
  dsimp only [value]
  rw [operational_eq_statistical P₁ Q₁ h₁, operational_eq_statistical P₂ Q₂ h₂,
    operational_eq_statistical _ _ (samePrior D)]
  exact eta_product_bounds (profiles S₁ S₂) (profiles T₁ T₂)
    (fun i s ↦ s i) (fun i s ↦ s i) (fun i t ↦ t i) (fun i t ↦ t i) C₁ C₂
    (fun i ↦ point (Classical.arbitrary (T₁ i))) (fun i ↦ point (Classical.arbitrary (T₂ i)))

/-- Appending a finite independent structure unchanged preserves exact-outcome regret. -/
theorem identical_factor (h₁ : P₁.prior = Q₁.prior) :
    value (productInfo P₁ P₂) (productInfo Q₁ P₂) = value P₁ Q₁ := by
  have h := operational_product_bounds P₁ Q₁ P₂ P₂ h₁ rfl
  dsimp only at h
  rw [show value P₂ P₂ = 0 from Regret.self_zero P₂] at h
  have lo := (le_max_left (value P₁ Q₁) 0).trans h.1
  linarith [h.2]

end Profiles
end QIS.IndependentProduct
