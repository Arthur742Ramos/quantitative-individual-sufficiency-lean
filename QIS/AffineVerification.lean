module

public import QIS.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Uniform pairs of field elements verify one reported label. The unnormalized
inequality below permits a response to the observed token and covers null rows. -/

@[expose] public noncomputable section

namespace QIS.AffineVerification

open Finset
open scoped BigOperators

variable {F : Type} [Field F]

abbrev Seed (F : Type) := F × F

def eval (k : Seed F) (r : F) : F := k.1 * r + k.2

/-- Recover the slope and intercept from evaluations at two distinct labels. -/
def pairEquiv (r s : F) (h : r ≠ s) : Seed F ≃ F × F where
  toFun k := (eval k r, eval k s)
  invFun v := let a := (v.2 - v.1) / (s - r); (a, v.1 - a*r)
  left_inv := by
    rintro ⟨a,b⟩
    have hn := sub_ne_zero.mpr h.symm
    apply Prod.ext <;> dsimp [eval] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨u,v⟩
    have hn := sub_ne_zero.mpr h.symm
    apply Prod.ext <;> dsimp [eval] <;> field_simp <;> ring

/-- Keeping the slope gives coordinates on the fiber of a single evaluation. -/
def tokenSlope (r : F) : Seed F ≃ F × F where
  toFun k := (eval k r, k.1)
  invFun v := (v.2, v.1 - v.2 * r)
  left_inv := by rintro ⟨a,b⟩; simp [eval]
  right_inv := by rintro ⟨u,a⟩; simp [eval]

variable [Fintype F] [DecidableEq F]

theorem sum_one_entry (r c : F) (v : ℝ) :
    (∑ k : Seed F, if eval k r = c then v else 0) = Fintype.card F * v := by
  calc
    _ = ∑ y : F × F, if y.1 = c then v else 0 :=
      (tokenSlope r).sum_comp (fun y ↦ if y.1 = c then v else 0)
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]; simp

/-- Every prescribed pair of tokens occurs under exactly one seed. -/
theorem sum_two_entries (r s : F) (h : r ≠ s) (c d : F) (v : ℝ) :
    (∑ k : Seed F, if eval k r = c then (if eval k s = d then v else 0) else 0) = v := by
  calc
    _ = ∑ y : F × F, if y.1 = c then (if y.2 = d then v else 0) else 0 :=
      (pairEquiv r s h).sum_comp (fun y ↦ if y.1 = c then (if y.2 = d then v else 0) else 0)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [Finset.sum_ite_irrel]

/-- A Bayesian response can choose all entries of its claim after seeing the genuine token.
The score is already weighted by the source signal mass. -/
theorem adaptive_bound {R Z : Type} (label : R ↪ F) (r : R) (d : F → R × F × Z)
    (score : R → Z → ℝ) (b m : ℝ) (hb : 0 ≤ b) (cap : ∀ u z, score u z ≤ m)
    (best : ∀ z, score r z ≤ b) (floor : m ≤ (Fintype.card F : ℝ) * b) :
    (∑ k : Seed F, let a := d (eval k (label r))
      if eval k (label a.1) = a.2.1 then score a.1 a.2.2 else 0) ≤ ∑ _ : Seed F, b := by
  classical
  let u (c : F) (k : Seed F) :=
    if eval k (label (d c).1) = (d c).2.1 then score (d c).1 (d c).2.2 else 0
  have cell (c : F) :
      (∑ k : Seed F, if eval k (label r) = c then u c k else 0) ≤ Fintype.card F * b := by
    by_cases hr : (d c).1 = r
    · by_cases hc : (d c).2.1 = c
      · have eq (k : Seed F) : (if eval k (label r) = c then u c k else 0) =
            (if eval k (label r) = c then score r (d c).2.2 else 0) := by
          by_cases hk : eval k (label r) = c <;> simp [u,hr,hc,hk]
        simp only [eq,sum_one_entry]
        exact mul_le_mul_of_nonneg_left (best _) (Nat.cast_nonneg _)
      · have hz (k : Seed F) : (if eval k (label r) = c then u c k else 0) = 0 := by
          by_cases hk : eval k (label r) = c
          · simp [hk,u,hr,Ne.symm hc]
          · simp [hk]
        simp only [hz,sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hb
    · have hne : label r ≠ label (d c).1 := fun e ↦ hr (label.injective e.symm)
      change (∑ k : Seed F, if eval k (label r) = c then
        (if eval k (label (d c).1) = (d c).2.1 then score (d c).1 (d c).2.2 else 0) else 0) ≤ _
      rw [sum_two_entries _ _ hne]
      exact (cap _ _).trans floor
  calc
    _ = ∑ c, ∑ k : Seed F, if eval k (label r) = c then u c k else 0 := by
      rw [sum_comm]; simp [u]
    _ ≤ ∑ _ : F, (Fintype.card F : ℝ) * b := sum_le_sum (fun c _ ↦ cell c)
    _ = _ := by simp [Fintype.card_prod, mul_assoc]

end QIS.AffineVerification
