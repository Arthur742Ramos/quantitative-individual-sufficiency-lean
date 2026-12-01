module

public import QIS.Posterior

/-! The private-deviation transport inequality. A response takes only the new own signal
and the own component of the recommended action. Integrands use the entire realized profile. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS
namespace Rows

variable {S T X A B : Type*} [Fintype S] [Fintype T] [Fintype X] [Fintype A]

def expected (p : Law A) (f : A → ℝ) : ℝ := ∑ a, p a * f a

lemma expected_mem_unit (p : Law A) (f : A → ℝ) (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    expected p f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (p.nonneg a) (h a).1, ?_⟩
  calc
    expected p f ≤ ∑ a, p a * 1 :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a).2 (p.nonneg a)
    _ = 1 := by simpa [mass] using p.sum_one

/-- Multiplies a row payoff by the full source law; no posterior on a null signal is required. -/
def follows (m : S → T → X → ℝ) (f : S → X → ℝ) : ℝ :=
  ∑ s, ∑ x, old m s x * f s x

def value (m : S → T → X → ℝ) (h : S → T → X → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ x, m s t x * h s t x

/-- After factoring out the private kernel, each new-signal response is an admissible
source response, separately at each old signal. -/
theorem transport_test (m : S → T → X → ℝ) (g : S → Law T) (f : S → X → ℝ)
    (h : S → T → X → ℝ) (hb : ∀ s t x, h s t x ∈ Set.Icc (0 : ℝ) 1)
    (hobed : ∀ s t, (∑ x, old m s x * h s t x) ≤ ∑ x, old m s x * f s x) :
    value m h - follows m f ≤ distance m g := by
  classical
  have row (s : S) :
      (∑ t, ∑ x, m s t x * h s t x) - (∑ x, old m s x * f s x) ≤
        ∑ t, tv (m s t) (fun x ↦ g s t * old m s x) := by
    let a (y : T × X) := m s y.1 y.2
    let b (y : T × X) := g s y.1 * old m s y.2
    let test (y : T × X) := h s y.1 y.2
    have hm : mass a = mass b := by
      have hg : (∑ t, g s t) = 1 := (g s).sum_one
      simp only [mass, a, b, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
        hg, one_mul]
      exact sum_fibers m s
    have ht := test_bound a b test hm (fun y ↦ (hb s y.1 y.2).1) (fun y ↦ (hb s y.1 y.2).2)
    have hdist :
        tv a b = ∑ t, tv (m s t) (fun x ↦ g s t * old m s x) := by
      simp only [tv, a, b, Fintype.sum_prod_type, Finset.sum_div]
    rw [hdist] at ht
    simp only [a, b, test, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at ht
    have haux := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
      mul_le_mul_of_nonneg_left (hobed s t) ((g s).nonneg t)
    rw [← Finset.sum_mul, show (∑ t, g s t) = 1 from (g s).sum_one, one_mul] at haux
    linarith
  simpa only [value, follows, distance, Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ row s)

/-- Every private response in the transported model is bounded by the same TV distance.
Here `a` is the joint recommendation, `own a` is its observed component, and `u x a b`
is the payoff after replacing that one component with `b`. -/
theorem private_deviation (m : S → T → X → ℝ) (g : S → Law T) (σ : S → X → Law A)
    (own : A → B) (u : X → A → B → ℝ) (hu : ∀ x a b, u x a b ∈ Set.Icc (0 : ℝ) 1)
    (hobed : ∀ s (d : B → B),
      (∑ x, old m s x * expected (σ s x) (fun a ↦ u x a (d (own a)))) ≤
        ∑ x, old m s x * expected (σ s x) (fun a ↦ u x a (own a)))
    (d : T → B → B) :
    value m (fun s t x ↦ expected (σ s x) (fun a ↦ u x a (d t (own a)))) -
      follows m (fun s x ↦ expected (σ s x) (fun a ↦ u x a (own a))) ≤ distance m g :=
  transport_test m g _ _ (fun _s _t x ↦ expected_mem_unit _ _ (fun a ↦ hu x a _))
    (fun s t ↦ hobed s (d t))

end Rows
end QIS
