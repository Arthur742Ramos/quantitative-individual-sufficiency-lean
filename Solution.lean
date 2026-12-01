module

public import QIS

/-! Proofs for the five Palomar declarations. Each proof uses the public QIS library. -/
@[expose] public noncomputable section

namespace QIS.Palomar

section
variable {X O N : Type*} [Fintype X] [Fintype O] [Fintype N]

/-- Conditional weights, with a specified probability law on a zero-mass row. -/
def normalize (a : X → ℝ) (fallback : Law X) (x : X) : ℝ :=
  if mass a = 0 then fallback x else a x / mass a

/-- Expected posterior total variation for one player's old/new signal rows. -/
def posteriorLoss (m : O → N → X → ℝ) (fallback : Law X) : ℝ :=
  ∑ r, ∑ z, mass (m r z) * tv (normalize (m r z) fallback) (normalize (Rows.old m r) fallback)
end

/-- The least common posterior tolerance certified by one coupling of the state and both profiles. -/
def posteriorCost {I W S T : Type} [Fintype W] [Fintype S] [Fintype T]
    {O N : I → Type} [∀ i, Fintype (O i)] [∀ i, Fintype (N i)]
    (P : Information W S) (Q : Information W T) (o : (i : I) → S → O i) (n : (i : I) → T → N i)
    (fallback : Law (W × S)) : ℝ :=
  sInf {e | 0 ≤ e ∧ ∃ C : Coupling P Q, ∀ i, posteriorLoss (C.rows (o i) (n i)) fallback ≤ e}

private theorem conditional_weights {X : Type*} [Fintype X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (fallback : Law X) : ((conditional a ha fallback : Law X) : X → ℝ) = normalize a fallback := by
  funext x
  by_cases hz : mass a = 0 <;> simp [normalize, conditional, hz]

private theorem gap_eq_loss {X O N : Type*} [Fintype X] [Fintype O] [Fintype N]
    (m : O → N → X → ℝ) (hm : ∀ r z x, 0 ≤ m r z x) (fallback : Law X) :
    Rows.gap m hm fallback = posteriorLoss m fallback := by
  simp only [Rows.gap, posteriorLoss, conditional_weights]

private theorem cost_eq_delta {I W S T : Type} [Fintype W] [Fintype S] [Fintype T]
    {O N : I → Type} [∀ i, Fintype (O i)] [∀ i, Fintype (N i)]
    (P : Information W S) (Q : Information W T) (o : (i : I) → S → O i) (n : (i : I) → T → N i)
    (fallback : Law (W × S)) : posteriorCost P Q o n fallback = Comparison.delta P Q o n fallback := by
  simp only [posteriorCost, Comparison.delta, Comparison.posterior, gap_eq_loss]

section
variable {I Ω : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
  (prior : P.prior = Q.prior)
include prior

/-- The worst exact-outcome regret over all finite games equals the optimal joint statistical error. -/
theorem exactComparison :
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) =
      Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i) := by
  exact operational_eq_statistical P Q prior

/-- Mean posterior movement bounds the operational cost above and within a factor two below. -/
theorem posteriorBounds (fallback : Law (Ω × ((i : I) → S i))) :
    posteriorCost P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback / 2 ≤
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∧
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ≤
      posteriorCost P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback := by
  rw [cost_eq_delta]
  exact quantitative_individual_sufficiency P Q prior fallback

end

/-- Operational cost for a population observing its own coordinates of each signal profile. -/
abbrev cost {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (P : Information W ((i : I) → A i)) (Q : Information W ((i : I) → B i)) :=
  Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)

/-- Revealing a Bernoulli state of probability p ≤ 1/2 to one initially uninformed player gives both sharp constants. -/
theorem bernoulliValues (p : ℝ) (hp : p ∈ Set.Icc 0 (1 / 2 : ℝ))
    (P : Information Bool Unit) (Q : Information Bool Bool)
    (hP : ∀ θ s, P.weight θ s = if θ then p else 1-p)
    (hQ : ∀ θ t, Q.weight θ t = if θ = t then (if θ then p else 1-p) else 0)
    (fallback : Law (Bool × Unit)) :
    Comparison.R P Q (fun (_ : Unit) ↦ id) (fun (_ : Unit) ↦ id) = p ∧
    posteriorCost P Q (fun (_ : Unit) ↦ id) (fun (_ : Unit) ↦ id) fallback = 2*p*(1-p) := by
  have eP : P = Sharpness.trivial p hp := by
    have he : P.weight = (Sharpness.trivial p hp).weight := funext fun θ ↦ funext (hP θ)
    cases P
    congr
  have eQ : Q = Sharpness.revealing p hp := by
    have he : Q.weight = (Sharpness.revealing p hp).weight := funext fun θ ↦ funext (hQ θ)
    cases Q
    congr
  subst P; subst Q
  rw [cost_eq_delta]
  obtain ⟨hr, _, hd⟩ := Sharpness.bernoulli_values p hp fallback
  exact ⟨hr, hd⟩

/-- For at least two players, one finite game attains the cost with the stated action count for each player. -/
theorem polynomialAttainment {I W : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype W]
    {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information W ((i : I) → S i)) (Q : Information W ((i : I) → T i))
    (hprior : P.prior = Q.prior) :
    let k := max 2 (max (Finset.univ.sup fun i ↦ Fintype.card (S i))
      (Finset.univ.sup fun i ↦ Fintype.card (T i)))
    let q := 2 ^ Nat.clog 2 k
    ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
      letI := hF
      letI := hN
      (∀ i, Fintype.card (A i) = Fintype.card (S i) * q^3 * Fintype.card (T i)) ∧
      ∃ (G : Game I W A) (σ : W → ((i : I) → S i) → Law ((i : I) → A i)),
        G.Obedient (fun i s ↦ s i) P σ ∧
        (∃ τ, Comparison.sameOutcome P Q σ τ ∧ ∀ i (d : T i → A i → A i),
          G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i ≤ cost P Q) ∧
        ∀ τ, Comparison.sameOutcome P Q σ τ → ∃ (i : I) (d : T i → A i → A i),
          cost P Q ≤ G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i := by
  obtain ⟨A, hF, hN, hcard, G, σ, hσ, _, ⟨τ, hout, hgain⟩, hall⟩ :=
    QIS.exact_polynomial_attainment P Q hprior
  let := hF
  let := hN
  exact ⟨A, hF, hN, hcard, G, σ, hσ, ⟨τ, hout, fun i d ↦
    (Regret.gain_le_maximum G _ Q τ i d).trans hgain.le⟩, hall⟩

private theorem product_of_weights {I W₁ W₂ : Type} [Fintype I] [DecidableEq I]
    [Fintype W₁] [Fintype W₂] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (P₁ : Information W₁ ((i : I) → A i)) (P₂ : Information W₂ ((i : I) → B i))
    (P : Information (W₁ × W₂) ((i : I) → A i × B i))
    (h : ∀ w s, P.weight w s = P₁.weight w.1 (fun i ↦ (s i).1) * P₂.weight w.2 (fun i ↦ (s i).2)) :
    P = IndependentProduct.productInfo P₁ P₂ := by
  classical
  let e : ((W₁ × ((i : I) → A i)) × (W₂ × ((i : I) → B i))) ≃
      ((W₁ × W₂) × ((i : I) → A i × B i)) :=
    ⟨fun x ↦ ((x.1.1,x.2.1),fun i ↦ (x.1.2 i,x.2.2 i)),
     fun y ↦ ((y.1.1,fun i ↦ (y.2 i).1),(y.1.2,fun i ↦ (y.2 i).2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : P.weight = (IndependentProduct.productInfo P₁ P₂).weight := by
    funext w s
    rw [h]
    change _ = pushWeight _ _ _
    unfold pushWeight
    have hm (x : (W₁ × ((i : I) → A i)) × (W₂ × ((i : I) → B i))) :
        IndependentProduct.pack (IndependentProduct.profiles A B) x.1 x.2 = e x := rfl
    simp only [hm, ← e.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  cases P
  congr

/-- For independent state/signal factors on the same players, unrestricted product games obey both bounds. -/
theorem independentProduct {I W₁ W₂ : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype W₁] [Fintype W₂] {S₁ S₂ T₁ T₂ : I → Type}
    [∀ i, Fintype (S₁ i)] [∀ i, Fintype (S₂ i)] [∀ i, Fintype (T₁ i)] [∀ i, Fintype (T₂ i)]
    [∀ i, Nonempty (S₁ i)] [∀ i, Nonempty (S₂ i)] [∀ i, Nonempty (T₁ i)] [∀ i, Nonempty (T₂ i)]
    (P₁ : Information W₁ ((i : I) → S₁ i)) (Q₁ : Information W₁ ((i : I) → T₁ i))
    (P₂ : Information W₂ ((i : I) → S₂ i)) (Q₂ : Information W₂ ((i : I) → T₂ i))
    (P : Information (W₁ × W₂) ((i : I) → S₁ i × S₂ i))
    (Q : Information (W₁ × W₂) ((i : I) → T₁ i × T₂ i))
    (h₁ : P₁.prior = Q₁.prior) (h₂ : P₂.prior = Q₂.prior)
    (hP : ∀ w s, P.weight w s = P₁.weight w.1 (fun i ↦ (s i).1) * P₂.weight w.2 (fun i ↦ (s i).2))
    (hQ : ∀ w t, Q.weight w t = Q₁.weight w.1 (fun i ↦ (t i).1) * Q₂.weight w.2 (fun i ↦ (t i).2)) :
    max (cost P₁ Q₁) (cost P₂ Q₂) ≤ cost P Q ∧
      cost P Q ≤ 1 - (1 - cost P₁ Q₁) * (1 - cost P₂ Q₂) := by
  rw [product_of_weights P₁ P₂ P hP, product_of_weights Q₁ Q₂ Q hQ]
  exact IndependentProduct.operational_product_bounds P₁ Q₁ P₂ Q₂ h₁ h₂

end QIS.Palomar
