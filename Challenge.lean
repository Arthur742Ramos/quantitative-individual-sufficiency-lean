module

public import Mathlib

/-!
# Exact cost of reproducing Bayes correlated equilibrium outcomes
All laws are finite. A decision rule draws an entire recommended action profile. Each
player sees only their own signal and recommendation. The source and target share a
state prior. A common coupling must fit both state–signal marginals simultaneously.
The benchmark uses exact equality of the joint state–action law and ex ante payoff gains.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS
section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Total mass of a finite weight function. -/
def mass (p : X → ℝ) : ℝ := ∑ x, p x

/-- A nonnegative finite probability mass function of total mass one. -/
structure Law (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  sum_one : mass weight = 1

instance : CoeFun (Law X) (fun _ ↦ X → ℝ) := ⟨Law.weight⟩

/-- Half the finite L¹ norm, also used on subprobabilities of unequal mass. -/
def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2
end

namespace Rows
variable {S T X : Type*} [Fintype S] [Fintype T] [Fintype X]

/-- Unnormalized joint rows grouped by original own signal, new own signal and hidden data. -/
def old (m : S → T → X → ℝ) (s : S) (x : X) : ℝ := ∑ t, m s t x

/-- Full joint TV distance to the old law followed by a private stochastic kernel. -/
def distance (m : S → T → X → ℝ) (g : S → Law T) : ℝ :=
  ∑ s, ∑ t, tv (m s t) (fun x ↦ g s t * old m s x)

variable {A : Type*} [Fintype A]
/-- Expected value of a function under a finite probability law. -/
def expected (p : Law A) (f : A → ℝ) : ℝ := ∑ a, p a * f a
end Rows

section
variable {Ω S T A O N : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]
  [Fintype O] [Fintype N]

/-- Joint probability law of the payoff state and an entire signal profile. -/
structure Information (Ω S : Type*) [Fintype Ω] [Fintype S] where
  weight : Ω → S → ℝ
  nonneg : ∀ ω s, 0 ≤ weight ω s
  total : (∑ ω, ∑ s, weight ω s) = 1

/-- State marginal obtained by summing over signal profiles. -/
def Information.prior (P : Information Ω S) (ω : Ω) : ℝ := mass (P.weight ω)

/-- A joint state/source/target law with the two prescribed marginals. -/
structure Coupling (P : Information Ω S) (Q : Information Ω T) where
  weight : Ω → S → T → ℝ
  nonneg : ∀ ω s t, 0 ≤ weight ω s t
  left : ∀ ω s, (∑ t, weight ω s t) = P.weight ω s
  right : ∀ ω t, (∑ s, weight ω s t) = Q.weight ω t

namespace Coupling
variable {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)

/-- Group the same coupling by one player's original and new observations. Hidden data
includes the state and full original profile; on a fixed own-signal fiber this is equivalent
to retaining the state and only opponents' signals. -/
def rows (observe : S → O) (newObserve : T → N) (r : O) (z : N) (x : Ω × S) : ℝ := by
  classical
  exact if observe x.2 = r then ∑ t, if newObserve t = z then C.weight x.1 x.2 t else 0 else 0

end Coupling
end

section
variable {Ω S T O N A : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype O] [Fintype N]
  [Fintype A] {P : Information Ω S} {Q : Information Ω T}

/-- Ex ante payoff, integrated over the state, signal profile and joint recommendations. -/
def payoff (P : Information Ω S) (σ : Ω → S → Law A) (v : Ω → S → A → ℝ) : ℝ :=
  ∑ ω, ∑ s, P.weight ω s * Rows.expected (σ ω s) (v ω s)

/-- Finite game, with every player's payoff in the unit interval. -/
structure Game (I Ω : Type*) (A : I → Type*) where
  utility : I → Ω → ((j : I) → A j) → ℝ
  bounded : ∀ i ω a, utility i ω a ∈ Set.Icc (0:ℝ) 1

namespace Game
variable {I : Type*} [Fintype I] [DecidableEq I] {Act : I → Type*} [∀ i, Fintype (Act i)]
  {Old New : I → Type*} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (G : Game I Ω Act)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

/-- Expected utility under faithful obedience. -/
def follow (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) (i : I) : ℝ :=
  payoff P σ (fun ω _ a ↦ G.utility i ω a)

/-- Utility after changing only one's own action using own signal and recommendation. -/
def deviate (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) (i : I)
    (d : Old i → Act i → Act i) : ℝ :=
  payoff P σ (fun ω s a ↦ G.utility i ω (Function.update a i (d (o i s) (a i))))

/-- Weighted source obedience at every original private signal against every response to
the private recommendation. Identities outside that own-signal cell are implicit. -/
def Obedient (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) : Prop := by
  classical
  exact ∀ i (r : Old i) (e : Act i → Act i),
    (∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (e (a i))))) ≤
      ∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (G.utility i x.1)
end Game
end

namespace Comparison
variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  [Fintype S] [Fintype T] {Old New : I → Type}
  [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (P : Information Ω S) (Q : Information Ω T)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

/-- Exact equality of the joint state and recommended action distribution. -/
def sameOutcome {A : Type} [Fintype A] (σ : Ω → S → Law A) (τ : Ω → T → Law A) : Prop :=
  ∀ ω a, (∑ t, Q.weight ω t * τ ω t a) = ∑ s, P.weight ω s * σ ω s a

/-- The set of common accuracy levels for all finite games and all obedient source rules. -/
def operational : Set ℝ := {e | 0 ≤ e ∧
  ∀ (Act : I → Type) [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)] (G : Game I Ω Act)
    (σ : Ω → S → Law (∀ i, Act i)), G.Obedient o P σ →
    ∃ τ : Ω → T → Law (∀ i, Act i), sameOutcome P Q σ τ ∧
      ∀ i (d : New i → Act i → Act i), G.deviate n Q τ i d - G.follow Q τ i ≤ e}

/-- The free-kernel bound uses one coupling, and one separately chosen private kernel
for each player. -/
def free : Set ℝ := {e | 0 ≤ e ∧ ∃ C : Coupling P Q, ∃ g : (i : I) → Old i → Law (New i),
  ∀ i, Rows.distance (C.rows (o i) (n i)) (g i) ≤ e}

/-- Infimum of universal exact-outcome regret tolerances. -/
def R : ℝ := sInf (operational P Q o n)
/-- Minimum maximum player error for a coupling and freely chosen private kernels. -/
def eta : ℝ := sInf (free P Q o n)
end Comparison
end QIS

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
  sorry

/-- Mean posterior movement bounds the operational cost above and within a factor two below. -/
theorem posteriorBounds (fallback : Law (Ω × ((i : I) → S i))) :
    posteriorCost P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback / 2 ≤
      Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ∧
    Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) ≤
      posteriorCost P Q (fun i s ↦ s i) (fun i t ↦ t i) fallback := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end QIS.Palomar
