module

public import QIS.IndependentProduct.Laws

/-! A probability-law presentation of the release's private joint-TV objective. -/
@[expose] public noncomputable section
open scoped BigOperators
open Finset
namespace QIS.IndependentProduct

variable {Ω S T O N : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype O] [Fintype N]

def infoLaw (P : Information Ω S) : Law (Ω × S) where
  weight x := P.weight x.1 x.2
  nonneg x := P.nonneg _ _
  sum_one := by simpa only [mass, Fintype.sum_prod_type] using P.total

def ofLaw (p : Law (Ω × S)) : Information Ω S where
  weight w s := p (w,s)
  nonneg w s := p.nonneg _
  total := by simpa only [mass, Fintype.sum_prod_type] using p.sum_one

@[simp] theorem info_ofLaw (p : Law (Ω × S)) : infoLaw (ofLaw p) = p := by cases p; rfl

def joint {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q) :
    Law ((Ω × S) × T) where
  weight x := C.weight x.1.1 x.1.2 x.2
  nonneg x := C.nonneg _ _ _
  sum_one := by simp only [mass, Fintype.sum_prod_type, C.left, P.total]

theorem avg_old {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (v : Ω × S → ℝ) : avg (joint C) (fun x ↦ v x.1) = avg (infoLaw P) v := by
  simp only [avg, joint, infoLaw, Fintype.sum_prod_type, ← sum_mul, C.left]

theorem avg_new {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (v : Ω × T → ℝ) : avg (joint C) (fun x ↦ v (x.1.1,x.2)) = avg (infoLaw Q) v := by
  simp only [avg, joint, infoLaw, Fintype.sum_prod_type]
  apply sum_congr rfl; intro w _
  rw [sum_comm]; simp only [← sum_mul, C.right]

def toCoupling (P : Information Ω S) (Q : Information Ω T) (p : Law ((Ω × S) × T))
    (hl : ∀ v, avg p (fun x ↦ v x.1) = avg (infoLaw P) v)
    (hr : ∀ v, avg p (fun x ↦ v (x.1.1,x.2)) = avg (infoLaw Q) v) : Coupling P Q where
  weight w s t := p ((w,s),t)
  nonneg _ _ _ := p.nonneg _
  left w s := by
    classical
    have h := hl (fun x ↦ if x = (w,s) then (1:ℝ) else 0)
    simp [avg, Fintype.sum_prod_type, Prod.ext_iff, ite_and, mul_ite, infoLaw] at h
    rw [sum_comm] at h
    simpa using h
  right w t := by
    classical
    have h := hr (fun x ↦ if x = (w,t) then (1:ℝ) else 0)
    simp [avg, Fintype.sum_prod_type, Prod.ext_iff, ite_and, mul_ite, infoLaw] at h
    rw [sum_comm] at h
    simpa using h

@[simp] theorem joint_toCoupling (P : Information Ω S) (Q : Information Ω T) (p hl hr) :
    joint (toCoupling P Q p hl hr) = p := by cases p; rfl

def actual {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q) (n : T → N) :
    Law ((Ω × S) × N) where
  weight y := pushWeight (C.weight y.1.1 y.1.2) n y.2
  nonneg y := sum_nonneg fun _ _ ↦ by split <;> first | apply C.nonneg | rfl
  sum_one := by
    simp only [mass, Fintype.sum_prod_type]
    have row (w : Ω) (s : S) : (∑ z, pushWeight (C.weight w s) n z) = P.weight w s :=
      (mass_push (C.weight w s) n).trans (C.left w s)
    simp only [row, P.total]

theorem avg_actual {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (n : T → N) (v : (Ω × S) × N → ℝ) :
    avg (actual C n) v = avg (joint C) (fun y ↦ v (y.1,n y.2)) := by
  simp only [avg, actual, joint, Fintype.sum_prod_type]
  apply sum_congr rfl; intro w _; apply sum_congr rfl; intro s _
  exact sum_push _ _ _

def simulated (P : Information Ω S) (o : S → O) (g : O → Law N) : Law ((Ω × S) × N) where
  weight y := P.weight y.1.1 y.1.2 * g (o y.1.2) y.2
  nonneg y := mul_nonneg (P.nonneg _ _) ((g _).nonneg _)
  sum_one := by
    simp only [mass, Fintype.sum_prod_type, ← mul_sum, show ∀ r, (∑ z, g r z) = 1 from
      fun r ↦ (g r).sum_one, mul_one, P.total]

omit [Fintype O] in
theorem avg_simulated (P : Information Ω S) (o : S → O) (g : O → Law N)
    (v : (Ω × S) × N → ℝ) :
    avg (simulated P o g) v = avg (infoLaw P) (fun x ↦ avg (g (o x.2)) (fun z ↦ v (x,z))) := by
  simp only [avg, simulated, infoLaw, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem rows_eq_dist {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : S → O) (n : T → N) (g : O → Law N) :
    Rows.distance (C.rows o n) g = dist (actual C n) (simulated P o g) := by
  classical
  have h := Duality.rows_distance_eq_residual (I := Unit) C (fun _ ↦ o) (fun _ ↦ n)
    (fun _ ↦ g) ()
  simpa only [dist, tv, actual, simulated, pushWeight, Duality.informationResidual,
    Fintype.sum_prod_type, Pi.zero_apply, sub_zero] using h

end QIS.IndependentProduct
