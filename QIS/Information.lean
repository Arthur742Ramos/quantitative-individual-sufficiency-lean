module

public import QIS.Posterior

/-! A common-prior coupling and exact transport of a recommendation outcome. The state
distribution may have zeros. Signal types may be heterogeneous profiles. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS

variable {Ω S T A O N : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]
  [Fintype O] [Fintype N]

structure Information (Ω S : Type*) [Fintype Ω] [Fintype S] where
  weight : Ω → S → ℝ
  nonneg : ∀ ω s, 0 ≤ weight ω s
  total : (∑ ω, ∑ s, weight ω s) = 1

def Information.prior (P : Information Ω S) (ω : Ω) : ℝ := mass (P.weight ω)

structure Coupling (P : Information Ω S) (Q : Information Ω T) where
  weight : Ω → S → T → ℝ
  nonneg : ∀ ω s t, 0 ≤ weight ω s t
  left : ∀ ω s, (∑ t, weight ω s t) = P.weight ω s
  right : ∀ ω t, (∑ s, weight ω s t) = Q.weight ω t

/-- Conditional independence over the common state supplies a feasible coupling, including
states of prior zero. -/
def independentCoupling (P : Information Ω S) (Q : Information Ω T) (h : P.prior = Q.prior)
    (ft : Law T) : Coupling P Q where
  weight ω s t := P.weight ω s * conditional (Q.weight ω) (Q.nonneg ω) ft t
  nonneg ω s t := mul_nonneg (P.nonneg ω s) ((conditional _ _ ft).nonneg t)
  left ω s := by
    rw [← Finset.mul_sum]
    change P.weight ω s * mass (conditional _ _ ft).weight = _
    rw [Law.sum_one, mul_one]
  right ω t := by
    rw [← Finset.sum_mul]
    change P.prior ω * _ = _
    rw [h]
    exact mass_mul_conditional _ _ _ _

namespace Coupling
variable {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)

/-- Group the same coupling by one player's original and new observations. Hidden data
includes the state and full original profile; on a fixed own-signal fiber this is equivalent
to retaining the state and only opponents' signals. -/
def rows (observe : S → O) (newObserve : T → N) (r : O) (z : N) (x : Ω × S) : ℝ := by
  classical
  exact if observe x.2 = r then ∑ t, if newObserve t = z then C.weight x.1 x.2 t else 0 else 0

omit [Fintype O] [Fintype N] in
lemma rows_nonneg (observe : S → O) (newObserve : T → N) (r : O) (z : N) (x : Ω × S) :
    0 ≤ C.rows observe newObserve r z x := by
  classical
  unfold rows
  split
  · exact Finset.sum_nonneg fun t _ ↦ by split <;> first | apply C.nonneg | rfl
  · rfl

omit [Fintype O] in
lemma old_rows (observe : S → O) (newObserve : T → N) (r : O) (x : Ω × S) :
    Rows.old (C.rows observe newObserve) r x =
      (by classical exact if observe x.2 = r then P.weight x.1 x.2 else 0 : ℝ) := by
  classical
  by_cases h : observe x.2 = r
  · simp only [Rows.old, rows, h, ite_true]
    rw [Finset.sum_comm]
    simp [C.left]
  · simp [Rows.old, rows, h]

/-- Unnormalized decision weights under the new structure. -/
def transport (σ : Ω → S → Law A) (ω : Ω) (t : T) (a : A) : ℝ :=
  ∑ s, C.weight ω s t * σ ω s a

lemma transport_nonneg (σ : Ω → S → Law A) (ω : Ω) (t : T) (a : A) :
    0 ≤ C.transport σ ω t a :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (C.nonneg ω s t) ((σ ω s).nonneg a)

lemma transport_mass (σ : Ω → S → Law A) (ω : Ω) (t : T) :
    mass (C.transport σ ω t) = Q.weight ω t := by
  unfold mass transport
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, show ∀ s, (∑ a, σ ω s a) = 1 from fun s ↦ (σ ω s).sum_one,
    mul_one] using C.right ω t

lemma transport_outcome (σ : Ω → S → Law A) (ω : Ω) (a : A) :
    (∑ t, C.transport σ ω t a) = ∑ s, P.weight ω s * σ ω s a := by
  unfold transport
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, C.left]

def rule (σ : Ω → S → Law A) (fa : Law A) (ω : Ω) (t : T) : Law A :=
  conditional (C.transport σ ω t) (C.transport_nonneg σ ω t) fa

lemma weight_mul_rule (σ : Ω → S → Law A) (fa : Law A) (ω : Ω) (t : T) (a : A) :
    Q.weight ω t * C.rule σ fa ω t a = C.transport σ ω t a := by
  rw [← C.transport_mass σ ω t]
  exact mass_mul_conditional _ _ _ _

/-- A normalized rule on the target produces the exact same joint state/action law. -/
theorem rule_preserves_outcome (σ : Ω → S → Law A) (fa : Law A) (ω : Ω) (a : A) :
    (∑ t, Q.weight ω t * C.rule σ fa ω t a) = ∑ s, P.weight ω s * σ ω s a := by
  simp only [C.weight_mul_rule, C.transport_outcome]

end Coupling
end QIS
