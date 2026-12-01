module

public import QIS.Information
public import QIS.Transport

/-! Normalized finite games and end-to-end transport of an exact state/action outcome.
Both original and new decision rules draw one joint action profile. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS

variable {Ω S T O N A : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype O] [Fintype N]
  [Fintype A] {P : Information Ω S} {Q : Information Ω T}

def payoff (P : Information Ω S) (σ : Ω → S → Law A) (v : Ω → S → A → ℝ) : ℝ :=
  ∑ ω, ∑ s, P.weight ω s * Rows.expected (σ ω s) (v ω s)

namespace Coupling

theorem integrate_rows (C : Coupling P Q) (o : S → O) (n : T → N) (v : O → N → Ω × S → ℝ) :
    Rows.value (C.rows o n) v =
      ∑ ω, ∑ s, ∑ t, C.weight ω s t * v (o s) (n t) (ω,s) := by
  classical
  have collect (x : Ω × S) :
      (∑ r, ∑ z, C.rows o n r z x * v r z x) =
        ∑ t, C.weight x.1 x.2 t * v (o x.2) (n t) x := by
    simp only [rows, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  calc
    _ = ∑ r, ∑ x, ∑ z, C.rows o n r z x * v r z x :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ x, ∑ r, ∑ z, C.rows o n r z x * v r z x := Finset.sum_comm
    _ = _ := by simp only [collect, Fintype.sum_prod_type]

theorem transport_payoff (C : Coupling P Q) (σ : Ω → S → Law A) (fa : Law A)
    (v : Ω → T → A → ℝ) :
    payoff Q (C.rule σ fa) v =
      ∑ ω, ∑ s, ∑ t, C.weight ω s t * Rows.expected (σ ω s) (v ω t) := by
  have hf (ω : Ω) (t : T) :
      Q.weight ω t * Rows.expected (C.rule σ fa ω t) (v ω t) =
        ∑ s, C.weight ω s t * Rows.expected (σ ω s) (v ω t) := by
    simp only [Rows.expected, Finset.mul_sum, ← mul_assoc, C.weight_mul_rule, transport,
      Finset.sum_mul]
    exact Finset.sum_comm
  unfold payoff
  simp_rw [hf]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)

end Coupling

structure Game (I Ω : Type*) (A : I → Type*) where
  utility : I → Ω → ((j : I) → A j) → ℝ
  bounded : ∀ i ω a, utility i ω a ∈ Set.Icc (0:ℝ) 1

namespace Game
variable {I : Type*} [Fintype I] [DecidableEq I] {Act : I → Type*} [∀ i, Fintype (Act i)]
  {Old New : I → Type*} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (G : Game I Ω Act)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

def follow (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) (i : I) : ℝ :=
  payoff P σ (fun ω _ a ↦ G.utility i ω a)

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

/-- A target decision rule may condition a unilateral deviation on the new own signal and
the own recommendation. The coupling and rule are shared by every player and deviation. -/
theorem transported_deviation (C : Coupling P Q) (σ : Ω → S → Law (∀ i, Act i))
    (hσ : G.Obedient o P σ) (fa : Law (∀ i, Act i)) (i : I) (d : New i → Act i → Act i)
    (g : Old i → Law (New i)) :
    G.deviate n Q (C.rule σ fa) i d - G.follow Q (C.rule σ fa) i ≤
      Rows.distance (C.rows (o i) (n i)) g := by
  classical
  let m := C.rows (o i) (n i)
  let k (_ : Old i) (x : Ω × S) := σ x.1 x.2
  let u (x : Ω × S) (a : (j : I) → Act j) (b : Act i) := G.utility i x.1 (Function.update a i b)
  have hb : ∀ r (e : Act i → Act i),
      (∑ x, Rows.old m r x * Rows.expected (k r x) (fun a ↦ u x a (e (a i)))) ≤
        ∑ x, Rows.old m r x * Rows.expected (k r x) (fun a ↦ u x a (a i)) := by
    intro r e
    simpa only [m, k, u, C.old_rows, Function.update_eq_self] using hσ i r e
  have hv := Rows.private_deviation m g k (fun a ↦ a i) u
    (fun x a b ↦ G.bounded i x.1 _) hb d
  have hfollow :
      Rows.follows m (fun r x ↦ Rows.expected (k r x) (fun a ↦ u x a (a i))) =
        G.follow Q (C.rule σ fa) i := by
    unfold Rows.follows
    simp only [m, k, u, C.old_rows, Function.update_eq_self]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_prod_type]
    unfold follow
    rw [C.transport_payoff]
    simp only [← Finset.sum_mul, C.left]
  rw [hfollow] at hv
  unfold deviate
  rw [C.transport_payoff]
  simpa only [m, C.integrate_rows, k, u] using hv

end Game
end QIS
