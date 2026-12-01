module

public import QIS.IndependentProduct.Witness

/-! Marginalize an arbitrary admissible coupling. Simulators are averaged against the other
factor's unconditional source law, so all private rows are defined without division. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.IndependentProduct

section Projection
variable {W S T W' S' T' : Type} [Fintype W] [Fintype S] [Fintype T]
  [Fintype W'] [Fintype S'] [Fintype T']
  {P : Information W S} {Q : Information W T} (C : Coupling P Q)
  (P' : Information W' S') (Q' : Information W' T')
  (w : W → W') (s : S → S') (t : T → T')
  (hl : ∀ v, avg (infoLaw P) (fun x ↦ v (w x.1,s x.2)) = avg (infoLaw P') v)
  (hr : ∀ v, avg (infoLaw Q) (fun x ↦ v (w x.1,t x.2)) = avg (infoLaw Q') v)

def projection : Coupling P' Q' := toCoupling P' Q'
  (push (joint C) (fun x ↦ ((w x.1.1,s x.1.2),t x.2)))
  (fun v ↦ (avg_push ..).trans ((avg_old C (fun x ↦ v (w x.1,s x.2))).trans (hl v)))
  (fun v ↦ (avg_push ..).trans ((avg_new C (fun x ↦ v (w x.1,t x.2))).trans (hr v)))

theorem projected_actual {N N' : Type} [Fintype N] [Fintype N']
    (n : T → N) (n' : T' → N') (j : N → N') (hn : ∀ x, j (n x) = n' (t x)) :
    push (actual C n) (fun x ↦ ((w x.1.1,s x.1.2),j x.2)) =
      actual (projection C P' Q' w s t hl hr) n' := by
  apply law_ext; intro v
  simp only [avg_actual, projection, avg_push, joint_toCoupling, hn]

end Projection

variable {W₁ W₂ S₁ S₂ T₁ T₂ S T : Type} [Fintype W₁] [Fintype W₂]
  [Fintype S₁] [Fintype S₂] [Fintype T₁] [Fintype T₂] [Fintype S] [Fintype T]
  (e : S ≃ S₁ × S₂) (l : T ≃ T₁ × T₂)
  {P₁ : Information W₁ S₁} {Q₁ : Information W₁ T₁}
  {P₂ : Information W₂ S₂} {Q₂ : Information W₂ T₂}

theorem left_marginal (P₁ : Information W₁ S₁) (P₂ : Information W₂ S₂) (v : W₁ × S₁ → ℝ) :
    avg (infoLaw (information e P₁ P₂)) (fun x ↦ v (x.1.1,(e x.2).1)) = avg (infoLaw P₁) v := by
  simp [pack]

theorem right_marginal (P₁ : Information W₁ S₁) (P₂ : Information W₂ S₂) (v : W₂ × S₂ → ℝ) :
    avg (infoLaw (information e P₁ P₂)) (fun x ↦ v (x.1.2,(e x.2).2)) = avg (infoLaw P₂) v := by
  simp [pack]

variable (C : Coupling (information e P₁ P₂) (information l Q₁ Q₂))

def leftCoupling : Coupling P₁ Q₁ := projection C _ _ Prod.fst
  (fun s ↦ (e s).1) (fun t ↦ (l t).1) (left_marginal e P₁ P₂) (left_marginal l Q₁ Q₂)

def rightCoupling : Coupling P₂ Q₂ := projection C _ _ Prod.snd
  (fun s ↦ (e s).2) (fun t ↦ (l t).2) (right_marginal e P₁ P₂) (right_marginal l Q₁ Q₂)

variable {O₁ O₂ N₁ N₂ : Type} [Fintype O₁] [Fintype O₂] [Fintype N₁] [Fintype N₂]
  (o₁ : S₁ → O₁) (o₂ : S₂ → O₂) (n₁ : T₁ → N₁) (n₂ : T₂ → N₂)
  (g : O₁ × O₂ → Law (N₁ × N₂))

def leftKernel (P₂ : Information W₂ S₂) (r : O₁) : Law N₁ :=
  mix (infoLaw P₂) (fun y ↦ push (g (r,o₂ y.2)) Prod.fst)

def rightKernel (P₁ : Information W₁ S₁) (r : O₂) : Law N₂ :=
  mix (infoLaw P₁) (fun x ↦ push (g (o₁ x.2,r)) Prod.snd)

omit [Fintype O₁] [Fintype O₂] in
theorem left_simulated :
    push (simulated (information e P₁ P₂) (both e o₁ o₂) g)
        (fun x ↦ ((x.1.1.1,(e x.1.2).1),x.2.1)) = simulated P₁ o₁ (leftKernel o₂ g P₂) := by
  apply law_ext; intro v
  simp [avg_simulated, leftKernel, both, pack]

omit [Fintype O₁] [Fintype O₂] in
theorem right_simulated :
    push (simulated (information e P₁ P₂) (both e o₁ o₂) g)
        (fun x ↦ ((x.1.1.2,(e x.1.2).2),x.2.2)) = simulated P₂ o₂ (rightKernel o₁ g P₁) := by
  apply law_ext; intro v
  simp only [avg_push, avg_simulated, avg_information, rightKernel, both, pack,
    Equiv.apply_symm_apply, avg_mix]
  apply avg_swap

theorem left_player_bound :
    Rows.distance ((leftCoupling e l C).rows o₁ n₁) (leftKernel o₂ g P₂) ≤
      Rows.distance (C.rows (both e o₁ o₂) (both l n₁ n₂)) g := by
  simp only [rows_eq_dist]
  rw [← left_simulated e o₁ o₂ g]
  change dist (actual (projection ..) n₁) _ ≤ _
  rw [← projected_actual C P₁ Q₁ Prod.fst (fun s ↦ (e s).1) (fun t ↦ (l t).1)
    (left_marginal e P₁ P₂) (left_marginal l Q₁ Q₂) (both l n₁ n₂) n₁ Prod.fst (fun _ ↦ rfl)]
  exact dist_push_le ..

theorem right_player_bound :
    Rows.distance ((rightCoupling e l C).rows o₂ n₂) (rightKernel o₁ g P₁) ≤
      Rows.distance (C.rows (both e o₁ o₂) (both l n₁ n₂)) g := by
  simp only [rows_eq_dist]
  rw [← right_simulated e o₁ o₂ g]
  change dist (actual (projection ..) n₂) _ ≤ _
  rw [← projected_actual C P₂ Q₂ Prod.snd (fun s ↦ (e s).2) (fun t ↦ (l t).2)
    (right_marginal e P₁ P₂) (right_marginal l Q₁ Q₂) (both l n₁ n₂) n₂ Prod.snd (fun _ ↦ rfl)]
  exact dist_push_le ..

end QIS.IndependentProduct
