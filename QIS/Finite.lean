module

public import Mathlib

/-! Finite masses, normalized null fibers, and total variation in the probability convention. -/

open scoped BigOperators
@[expose] public noncomputable section
namespace QIS

variable {X Y : Type*} [Fintype X] [Fintype Y]

def mass (p : X → ℝ) : ℝ := ∑ x, p x

structure Law (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  sum_one : mass weight = 1

instance : CoeFun (Law X) (fun _ ↦ X → ℝ) := ⟨Law.weight⟩

def point (x : X) : Law X := by
  classical
  exact ⟨fun y ↦ if x = y then 1 else 0, fun y ↦ by split <;> norm_num, by simp [mass]⟩

lemma zero_of_mass_zero {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hz : mass p = 0) (x : X) :
    p x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp i)).mp hz x (Finset.mem_univ x)

/-- The caller chooses the normalized row to use on a null event. -/
def conditional (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (fallback : Law X) : Law X := by
  classical
  by_cases hz : mass p = 0
  · exact fallback
  · exact ⟨fun x ↦ p x / mass p, fun x ↦ div_nonneg (hp x) (Finset.sum_nonneg fun i _ ↦ hp i),
      by simp only [mass, ← Finset.sum_div]; exact div_self hz⟩

theorem conditional_null (p : X → ℝ) (hp) (fallback : Law X) (hz : mass p = 0) :
    conditional p hp fallback = fallback := by simp [conditional, hz]

theorem mass_mul_conditional (p : X → ℝ) (hp) (fallback : Law X) (x : X) :
    mass p * conditional p hp fallback x = p x := by
  by_cases hz : mass p = 0
  · rw [hz, zero_mul, zero_of_mass_zero hp hz x]
  · simp [conditional, hz, mul_div_cancel₀]

/-- Half the finite L¹ norm, also used on subprobabilities of unequal mass. -/
def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem tv_nonneg (p q : X → ℝ) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

theorem tv_symm (p q : X → ℝ) : tv p q = tv q p := by simp only [tv, abs_sub_comm (p _) (q _)]

theorem tv_triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ abs_sub_le (p x) (q x) (r x)
  unfold tv
  rw [Finset.sum_add_distrib] at h
  linarith

theorem tv_scale (p q : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    tv (fun x ↦ c * p x) (fun x ↦ c * q x) = c * tv p q := by
  simp only [tv, ← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
  ring

theorem tv_scale_same (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (c d : ℝ) :
    tv (fun x ↦ c * p x) (fun x ↦ d * p x) = |c - d| * mass p / 2 := by
  simp only [tv, ← sub_mul, abs_mul, abs_of_nonneg (hp _), ← Finset.mul_sum, mass]

theorem abs_mass_sub_le (p q : X → ℝ) : |mass p - mass q| ≤ 2 * tv p q := by
  simp only [mass, tv, ← Finset.sum_sub_distrib]
  have h := Finset.abs_sum_le_sum_abs (fun x ↦ p x - q x) (Finset.univ : Finset X)
  linarith

theorem positive_gap_eq_tv (p q : X → ℝ) (heq : mass p = mass q) :
    (∑ x, max (p x - q x) 0) = tv p q := by
  have h (v : ℝ) : max v 0 = (|v| + v) / 2 := by
    by_cases hv : 0 ≤ v
    · rw [max_eq_left hv, abs_of_nonneg hv]; ring
    · rw [max_eq_right (le_of_not_ge hv), abs_of_nonpos (le_of_not_ge hv)]; ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (_ + (mass p - mass q)) / 2 = _
  rw [heq, sub_self, add_zero]
  rfl

/-- One payoff in [0,1] costs at most one TV, even with a state-dependent recommendation kernel. -/
theorem test_bound (p q f : X → ℝ) (heq : mass p = mass q)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) :
    (∑ x, p x * f x) - (∑ x, q x * f x) ≤ tv p q := by
  rw [← positive_gap_eq_tv p q heq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← sub_mul]
  by_cases h : 0 ≤ p x - q x
  · simpa [max_eq_left h] using mul_le_mul_of_nonneg_left (hhi x) h
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hlo x)

theorem positive_indicator_attains (p q : X → ℝ) (heq : mass p = mass q) :
    (∑ x, if q x < p x then p x - q x else 0) = tv p q := by
  rw [← positive_gap_eq_tv p q heq]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm

end QIS
