module

public import QIS.IndependentProduct.Views

/-! Independent source/target laws, a feasible product coupling, and its private errors. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.IndependentProduct

variable {W₁ W₂ S₁ S₂ T₁ T₂ S T : Type} [Fintype W₁] [Fintype W₂]
  [Fintype S₁] [Fintype S₂] [Fintype T₁] [Fintype T₂] [Fintype S] [Fintype T]

def pack {A B C D E : Type} (e : C ≃ D × E) (x : A × D) (y : B × E) :
    (A × B) × C := ((x.1,y.1),e.symm (x.2,y.2))

def information (e : S ≃ S₁ × S₂) (P₁ : Information W₁ S₁) (P₂ : Information W₂ S₂) :
    Information (W₁ × W₂) S :=
  ofLaw (push (pair (infoLaw P₁) (infoLaw P₂)) (fun xy ↦ pack e xy.1 xy.2))

@[simp] theorem avg_information (e : S ≃ S₁ × S₂) (P₁ : Information W₁ S₁)
    (P₂ : Information W₂ S₂) (v : (W₁ × W₂) × S → ℝ) :
    avg (infoLaw (information e P₁ P₂)) v =
      avg (infoLaw P₁) (fun x ↦ avg (infoLaw P₂) (fun y ↦ v (pack e x y))) := by
  simp [information]

private theorem map_two {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (p : Law A) (q : Law B) (u : Law D) (v : Law E) (j : A → D) (k : B → E)
    (hj : ∀ a, avg p (fun x ↦ a (j x)) = avg u a)
    (hk : ∀ a, avg q (fun y ↦ a (k y)) = avg v a) (f : D → E → ℝ) :
    avg p (fun x ↦ avg q (fun y ↦ f (j x) (k y))) =
      avg u (fun x ↦ avg v (f x)) := by
  simp_rw [hk (f (j _))]
  exact hj (fun x ↦ avg v (f x))

variable (e : S ≃ S₁ × S₂) (l : T ≃ T₁ × T₂)
  {P₁ : Information W₁ S₁} {Q₁ : Information W₁ T₁}
  {P₂ : Information W₂ S₂} {Q₂ : Information W₂ T₂}

def jointProduct (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂) :=
  push (pair (joint C₁) (joint C₂)) (fun xy ↦
    (pack e xy.1.1 xy.2.1,l.symm (xy.1.2,xy.2.2)))

def productCoupling (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂) :
    Coupling (information e P₁ P₂) (information l Q₁ Q₂) :=
  toCoupling _ _ (jointProduct e l C₁ C₂)
    (fun v ↦ by
      simp only [jointProduct, avg_push, avg_pair, avg_information]
      exact map_two _ _ _ _ Prod.fst Prod.fst (avg_old C₁) (avg_old C₂)
        (fun x y ↦ v (pack e x y)))
    (fun v ↦ by
      simp only [jointProduct, avg_push, avg_pair, avg_information]
      exact map_two _ _ _ _ (fun x : (W₁ × S₁) × T₁ ↦ (x.1.1,x.2))
        (fun x : (W₂ × S₂) × T₂ ↦ (x.1.1,x.2))
        (avg_new C₁) (avg_new C₂) (fun x y ↦ v (pack l x y)))

@[simp] theorem joint_productCoupling (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂) :
    joint (productCoupling e l C₁ C₂) = jointProduct e l C₁ C₂ := joint_toCoupling ..

/-- Paired private signals; the equivalence arranges the full profiles by factor. -/
def both {A B C D E : Type} (e : C ≃ D × E) (f : D → A) (g : E → B) (s : C) : A × B :=
  (f (e s).1,g (e s).2)

variable {O₁ O₂ N₁ N₂ : Type} [Fintype O₁] [Fintype O₂] [Fintype N₁] [Fintype N₂]
  (o₁ : S₁ → O₁) (o₂ : S₂ → O₂) (n₁ : T₁ → N₁) (n₂ : T₂ → N₂)

def kernelProduct (g₁ : O₁ → Law N₁) (g₂ : O₂ → Law N₂) (r : O₁ × O₂) :
    Law (N₁ × N₂) := pair (g₁ r.1) (g₂ r.2)

def packView {A B : Type} (xy : ((W₁ × S₁) × A) × ((W₂ × S₂) × B)) :
    ((W₁ × W₂) × S) × (A × B) := (pack e xy.1.1 xy.2.1,(xy.1.2,xy.2.2))

theorem actual_product (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂) :
    actual (productCoupling e l C₁ C₂) (both l n₁ n₂) =
      push (pair (actual C₁ n₁) (actual C₂ n₂)) (packView e) := by
  apply law_ext; intro v
  simp only [avg_actual, joint_productCoupling, jointProduct, avg_push, avg_pair, both,
    Equiv.apply_symm_apply, packView]

omit [Fintype O₁] [Fintype O₂] in
theorem simulated_product (g₁ : O₁ → Law N₁) (g₂ : O₂ → Law N₂) :
    simulated (information e P₁ P₂) (both e o₁ o₂) (kernelProduct g₁ g₂) =
      push (pair (simulated P₁ o₁ g₁) (simulated P₂ o₂ g₂)) (packView e) := by
  apply law_ext; intro v
  simp only [avg_simulated, avg_information, avg_push, avg_pair, both, pack, packView,
    Equiv.apply_symm_apply, kernelProduct]
  congr 1; funext x
  apply avg_swap

/-- Simultaneous playerwise estimate for the explicit product witness. -/
theorem product_player_bound (C₁ : Coupling P₁ Q₁) (C₂ : Coupling P₂ Q₂)
    (g₁ : O₁ → Law N₁) (g₂ : O₂ → Law N₂) :
    Rows.distance ((productCoupling e l C₁ C₂).rows (both e o₁ o₂) (both l n₁ n₂))
        (kernelProduct g₁ g₂) ≤
      1 - (1 - Rows.distance (C₁.rows o₁ n₁) g₁) * (1 - Rows.distance (C₂.rows o₂ n₂) g₂) := by
  simp only [rows_eq_dist, actual_product, simulated_product]
  exact (dist_push_le _ _ _).trans (dist_pair ..)

end QIS.IndependentProduct
