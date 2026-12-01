module

public import QIS.Transport

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS

variable {X Y : Type*} [Fintype X] [Fintype Y]

def uniform [Nonempty X] : Law X where
  weight _ := 1 / Fintype.card X
  nonneg _ := by positivity
  sum_one := by simp [mass, Fintype.card_ne_zero]

/-- Mass pushed along a deterministic report map. -/
def pushWeight (p : X → ℝ) (h : X → Y) (y : Y) : ℝ := by
  classical exact ∑ x, if h x = y then p x else 0

theorem sum_push (p : X → ℝ) (h : X → Y) (v : Y → ℝ) :
    (∑ y, pushWeight p h y * v y) = ∑ x, p x * v (h x) := by
  classical
  simp only [pushWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem mass_push (p : X → ℝ) (h : X → Y) : mass (pushWeight p h) = mass p := by
  simpa [mass] using sum_push p h (fun _ ↦ 1)

def push (p : Law X) (h : X → Y) : Law Y where
  weight := pushWeight p h
  nonneg y := Finset.sum_nonneg fun x _ ↦ by split <;> first | apply p.nonneg | rfl
  sum_one := (mass_push _ _).trans p.sum_one

@[simp] theorem expected_push (p : Law X) (h : X → Y) (v : Y → ℝ) :
    Rows.expected (push p h) v = Rows.expected p (v ∘ h) := sum_push _ _ _

theorem expected_uniform [Nonempty X] (v : X → ℝ) :
    Rows.expected uniform v = (∑ x, v x) / Fintype.card X := by
  simp [Rows.expected, uniform, div_eq_inv_mul, Finset.mul_sum]

end QIS
