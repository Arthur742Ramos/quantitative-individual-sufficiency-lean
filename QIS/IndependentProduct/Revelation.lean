module

public import QIS.IndependentProduct.Comparison

/-! Exact cost when original signals are constant and every new signal is a function of
the state. Zeros in the prior and heterogeneous private alphabets are allowed. -/
@[expose] public noncomputable section
open scoped BigOperators
open Finset
namespace QIS.IndependentProduct

variable {I W : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype W]
  (O : I → Type) [∀ i, Fintype (O i)] [∀ i, Unique (O i)]
  {N : I → Type} [∀ i, Fintype (N i)] [∀ i, Nonempty (N i)]
  (p : Law W) (d : W → (i : I) → N i)

def blank : Information W ((i : I) → O i) where
  weight w _ := p w
  nonneg w _ := p.nonneg w
  total := by simpa only [Fintype.sum_unique] using (show (∑ w, p w) = 1 from p.sum_one)

def deterministic : Information W ((i : I) → N i) := by
  classical
  exact ⟨fun w t ↦ if t = d w then p w else 0,fun w t ↦ by split <;> first | apply p.nonneg | rfl,
    by simpa using (show (∑ w, p w) = 1 from p.sum_one)⟩

omit [Nonempty I] [∀ i, Nonempty (N i)] in
theorem deterministic_prior : (blank O p).prior = (deterministic p d).prior := by
  classical
  funext w; simp [Information.prior, mass, blank, deterministic]

def signalLaw (i : I) := push p (fun w ↦ d w i)

private theorem atom_le_one {A : Type} [Fintype A] (u : Law A) (a : A) : u a ≤ 1 :=
  (single_le_sum (fun x _ ↦ u.nonneg x) (mem_univ a)).trans_eq u.sum_one

omit [Nonempty I] [∀ i, Nonempty (N i)] in
theorem deterministic_distance (C : Coupling (blank O p) (deterministic p d))
    (i : I) (g : O i → Law (N i)) :
    Rows.distance (C.rows (fun s ↦ s i) (fun t ↦ t i)) g =
      1 - avg (signalLaw p d i) (g default).weight := by
  classical
  have fixed (w) (s : (i : I) → O i) (t) : C.weight w s t = (if t = d w then p w else 0) := by
    rw [Subsingleton.elim s default]
    simpa only [Fintype.sum_unique, deterministic] using C.right w t
  have marginal (w) (s : (i : I) → O i) (z : N i) :
      (actual C (fun t ↦ t i)) ((w,s),z) = (if d w i = z then p w else 0) := by
    change (∑ t, if t i = z then C.weight w s t else 0) = _
    have term (t : (i : I) → N i) :
        (if t i = z then C.weight w s t else 0) =
          (if t = d w then (if d w i = z then p w else 0) else 0) := by
      rw [fixed]; by_cases h : t = d w <;> simp [h]
    simp [term]
  have overlap (w) (z : N i) :
      min (if d w i = z then p w else 0) (p w * g default z) =
        (if d w i = z then p w * g default z else 0) := by
    split_ifs
    · exact min_eq_right (by simpa using mul_le_mul_of_nonneg_left (atom_le_one (g default) z) (p.nonneg w))
    · exact min_eq_left (mul_nonneg (p.nonneg w) ((g default).nonneg z))
  rw [rows_eq_dist]
  have h := one_sub_dist (actual C (fun t ↦ t i)) (simulated (blank O p) (fun s ↦ s i) g)
  have hsum : (∑ x, min ((actual C (fun t ↦ t i)) x)
        ((simulated (blank O p) (fun s ↦ s i) g) x)) = ∑ w, p w * g default (d w i) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    apply sum_congr rfl; intro w _
    calc
      _ = ∑ z, if d w i = z then p w * g default z else 0 := by
        apply sum_congr rfl; intro z _
        rw [marginal w default z]
        change min _ (p w * g ((default : (i : I) → O i) i) z) = _
        rw [Subsingleton.elim ((default : (i : I) → O i) i) (default : O i)]
        exact overlap w z
      _ = _ := by simp
  rw [hsum] at h
  rw [signalLaw, avg_push, avg]
  linarith

/-- Given private modes and a player with the smallest modal mass, the operational cost
is exactly that player's probability of a nonmodal signal. -/
theorem deterministic_value (mode : (i : I) → N i) (j : I)
    (top : ∀ i z, signalLaw p d i z ≤ signalLaw p d i (mode i))
    (worst : ∀ i, signalLaw p d j (mode j) ≤ signalLaw p d i (mode i)) :
    value (blank O p) (deterministic p d) = 1 - signalLaw p d j (mode j) := by
  classical
  rw [value, operational_eq_statistical _ _ (deterministic_prior O p d)]
  let C := independentCoupling _ _ (deterministic_prior O p d) (point mode)
  let f := fun i ↦ point (mode i)
  apply le_antisymm
  · apply eta_le_feasible _ _ (sub_nonneg.mpr (atom_le_one _ _)) C (fun i _ ↦ f i)
    intro i
    rw [deterministic_distance]
    simpa [avg, f, point, mul_ite] using sub_le_sub_left (worst i) 1
  · obtain ⟨D,g,h⟩ := optimal_rows (fun i (s : (i : I) → O i) ↦ s i)
      (fun i (t : (i : I) → N i) ↦ t i) C f
    have hh := h j
    rw [deterministic_distance] at hh
    have bound : avg (signalLaw p d j) (g j default).weight ≤ signalLaw p d j (mode j) := by
      calc
        _ ≤ ∑ z, signalLaw p d j (mode j) * g j default z :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (top j z) ((g j default).nonneg z)
        _ = _ := by rw [← mul_sum, show (∑ z, g j default z) = 1 from (g j default).sum_one, mul_one]
    linarith

end QIS.IndependentProduct
