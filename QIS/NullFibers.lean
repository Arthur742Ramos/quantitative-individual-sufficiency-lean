module

public import QIS.Posterior

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Rows

/-- Every old signal and every joint observation may choose its own normalized law on a
null fiber. The expected discrepancy equals the public comparison using any one reference
fallback. The proof assumes no positive prior, signal, or observation probabilities. -/
theorem gap_with_fiberwise_choices {S T X : Type*} [Fintype S] [Fintype T] [Fintype X]
    (m : S → T → X → ℝ) (hm : ∀ r z x, 0 ≤ m r z x)
    (oldFallback : S → Law X) (jointFallback : S → T → Law X) (reference : Law X) :
    (∑ r, ∑ z, mass (m r z) * tv (conditional (m r z) (hm r z) (jointFallback r z))
      (conditional (old m r) (old_nonneg m hm r) (oldFallback r))) = gap m hm reference := by
  unfold gap
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro z _
  by_cases hz : mass (m r z) = 0
  · simp only [hz,zero_mul]
  have ho : mass (old m r) ≠ 0 := by
    intro h
    apply hz
    rw [← old_mass_mul_canonical m hm (point z) r z,h,zero_mul]
  simp only [conditional,hz,ho,↓reduceDIte]

end QIS.Rows
