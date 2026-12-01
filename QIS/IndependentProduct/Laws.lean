module

public import QIS.Main
public import QIS.Pushforward

/-! Finite probability calculus for independent products and projections. -/
@[expose] public noncomputable section
open scoped BigOperators
open Finset
namespace QIS.IndependentProduct

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

def avg (p : Law X) (v : X → ℝ) := ∑ x, p x * v x

theorem law_ext {p q : Law X} (h : ∀ v, avg p v = avg q v) : p = q := by
  classical
  have hw : p.weight = q.weight := by
    funext x
    simpa [avg, mul_ite] using h (fun y ↦ if y = x then 1 else 0)
  cases p; cases q; congr

@[simp] theorem avg_push (p : Law X) (j : X → Y) (v : Y → ℝ) :
    avg (push p j) v = avg p (fun x ↦ v (j x)) := sum_push _ _ _

@[simp] theorem avg_const (p : Law X) (c : ℝ) : avg p (fun _ ↦ c) = c := by
  change (∑ x, p x * c) = c
  rw [← sum_mul, show (∑ x, p x) = 1 from p.sum_one, one_mul]

theorem avg_mul (p : Law X) (f : X → ℝ) (c : ℝ) :
    avg p (fun x ↦ c * f x) = c * avg p f := by
  simp only [avg, mul_sum]; apply sum_congr rfl; intros; ring

def mix (p : Law X) (k : X → Law Y) : Law Y where
  weight y := ∑ x, p x * k x y
  nonneg y := sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg _) ((k x).nonneg _)
  sum_one := by
    unfold mass
    rw [sum_comm]
    simpa only [← mul_sum, show ∀ x, (∑ y, k x y) = 1 from fun x ↦ (k x).sum_one, mul_one]
      using (show (∑ x, p x) = 1 from p.sum_one)

@[simp] theorem avg_mix (p : Law X) (k : X → Law Y) (v : Y → ℝ) :
    avg (mix p k) v = avg p (fun x ↦ avg (k x) v) := by
  simp only [avg, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem avg_swap (p : Law X) (q : Law Y) (v : X → Y → ℝ) :
    avg p (fun x ↦ avg q (v x)) = avg q (fun y ↦ avg p (fun x ↦ v x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intros; apply sum_congr rfl; intros; ring

def pair (p : Law X) (q : Law Y) : Law (X × Y) where
  weight x := p x.1 * q x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by
    rw [mass, Fintype.sum_prod_type]
    simpa only [← mul_sum, show (∑ y, q y) = 1 from q.sum_one, mul_one] using (show (∑ x, p x) = 1 from p.sum_one)

@[simp] theorem avg_pair (p : Law X) (q : Law Y) (v : X × Y → ℝ) :
    avg (pair p q) v = avg p (fun x ↦ avg q (fun y ↦ v (x,y))) := by
  simp [avg, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem avg_pair_snd (p : Law X) (q : Law Y) (v : Y → ℝ) :
    avg (pair p q) (fun x ↦ v x.2) = avg q v := by simp

def dist (p q : Law X) := tv p.weight q.weight

theorem dist_push_le (p q : Law X) (h : X → Y) :
    dist (push p h) (push q h) ≤ dist p q := by
  classical
  unfold dist tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ y, |∑ x, if h x = y then p x - q x else 0| := by
      apply sum_congr rfl; intro y _
      simp only [push, pushWeight, ← sum_sub_distrib]
      congr 1; apply sum_congr rfl; intro x _; split <;> simp
    _ ≤ ∑ y, ∑ x, |if h x = y then p x - q x else 0| :=
      sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ = _ := by rw [sum_comm]; simp [apply_ite abs]

theorem one_sub_dist (p q : Law X) :
    1 - dist p q = ∑ x, min (p x) (q x) := by
  have h : (∑ x, |p x - q x|) = ∑ x, (p x + q x - 2 * min (p x) (q x)) := by
    apply sum_congr rfl; intro x _
    rcases le_total (p x) (q x) with hl | hl
    · rw [min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl)]; ring
    · rw [min_eq_right hl, abs_of_nonneg (sub_nonneg.mpr hl)]; ring
  change 1 - (∑ x, |p x - q x|) / 2 = _
  rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, show (∑ x, p x) = 1 from p.sum_one,
    show (∑ x, q x) = 1 from q.sum_one]; ring

theorem dist_le_one (p q : Law X) : dist p q ≤ 1 := by
  have h : 0 ≤ 1 - dist p q := (one_sub_dist p q) ▸
    sum_nonneg (fun x _ ↦ le_min (p.nonneg x) (q.nonneg x))
  linarith

theorem dist_pair (p q : Law X) (u v : Law Y) :
    dist (pair p u) (pair q v) ≤ 1 - (1 - dist p q) * (1 - dist u v) := by
  have h : (1 - dist p q) * (1 - dist u v) ≤ 1 - dist (pair p u) (pair q v) := by
    rw [one_sub_dist, one_sub_dist, one_sub_dist, Fintype.sum_prod_type, sum_mul]
    apply sum_le_sum; intro x _; rw [mul_sum]; apply sum_le_sum; intro y _
    exact le_min
      (mul_le_mul (min_le_left ..) (min_le_left ..) (le_min (u.nonneg _) (v.nonneg _)) (p.nonneg _))
      (mul_le_mul (min_le_right ..) (min_le_right ..) (le_min (u.nonneg _) (v.nonneg _)) (q.nonneg _))
  linarith

end QIS.IndependentProduct
