module

public import QIS.Finite

/-! Old and enlarged private posteriors for one player's marginal of a common coupling. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS
namespace Rows

variable {S T X : Type*} [Fintype S] [Fintype T] [Fintype X]

/-- Unnormalized joint rows grouped by original own signal, new own signal and hidden data. -/
def old (m : S → T → X → ℝ) (s : S) (x : X) : ℝ := ∑ t, m s t x

omit [Fintype S] [Fintype X] in
lemma old_nonneg (m : S → T → X → ℝ) (hm : ∀ s t x, 0 ≤ m s t x) (s : S) (x : X) :
    0 ≤ old m s x := Finset.sum_nonneg fun t _ ↦ hm s t x

omit [Fintype S] in
lemma sum_fibers (m : S → T → X → ℝ) (s : S) :
    mass (fun t ↦ mass (m s t)) = mass (old m s) := Finset.sum_comm

/-- The actual new signal law given the old own signal, normalized even on null old signals. -/
def canonical (m : S → T → X → ℝ) (hm : ∀ s t x, 0 ≤ m s t x) (fallback : Law T) (s : S) :
    Law T := conditional (fun t ↦ mass (m s t))
      (fun t ↦ Finset.sum_nonneg fun x _ ↦ hm s t x) fallback

omit [Fintype S] in
lemma old_mass_mul_canonical (m : S → T → X → ℝ) (hm) (fallback : Law T) (s : S) (t : T) :
    mass (old m s) * canonical m hm fallback s t = mass (m s t) := by
  rw [← sum_fibers]; apply mass_mul_conditional

/-- Mean TV between the original posterior and the posterior conditional on both private signals. -/
def gap (m : S → T → X → ℝ) (hm : ∀ s t x, 0 ≤ m s t x) (fallback : Law X) : ℝ :=
  ∑ s, ∑ t, mass (m s t) * tv (conditional (m s t) (hm s t) fallback)
    (conditional (old m s) (old_nonneg m hm s) fallback)

/-- Full joint TV distance to the old law followed by a private stochastic kernel. -/
def distance (m : S → T → X → ℝ) (g : S → Law T) : ℝ :=
  ∑ s, ∑ t, tv (m s t) (fun x ↦ g s t * old m s x)

/-- Multiplying by an observation's mass cancels both posterior denominators. The formula
includes both kinds of null observation. -/
theorem gap_eq_canonical_distance (m : S → T → X → ℝ) (hm) (fx : Law X) (ft : Law T) :
    gap m hm fx = distance m (canonical m hm ft) := by
  unfold gap distance
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hn : 0 ≤ mass (m s t) := Finset.sum_nonneg fun x _ ↦ hm s t x
  rw [← tv_scale _ _ hn]
  congr 1
  · funext x; exact mass_mul_conditional _ _ _ x
  · funext x
    calc
      mass (m s t) * conditional (old m s) (old_nonneg m hm s) fx x =
        canonical m hm ft s t * (mass (old m s) *
          conditional (old m s) (old_nonneg m hm s) fx x) := by
          rw [← old_mass_mul_canonical m hm ft s t]; ring
      _ = _ := by rw [mass_mul_conditional]

theorem gap_independent_of_null_choice (m : S → T → X → ℝ) (hm) (f f' : Law X) (ft : Law T) :
    gap m hm f = gap m hm f' := by
  rw [gap_eq_canonical_distance m hm f ft, gap_eq_canonical_distance m hm f' ft]

omit [Fintype S] in
private lemma canonical_movement (m : S → T → X → ℝ) (hm) (g : S → Law T) (ft : Law T)
    (s : S) (t : T) :
    tv (fun x ↦ g s t * old m s x) (fun x ↦ canonical m hm ft s t * old m s x) ≤
      tv (m s t) (fun x ↦ g s t * old m s x) := by
  have hmass : mass (fun x ↦ g s t * old m s x) = g s t * mass (old m s) := by
    simp only [mass, Finset.mul_sum]
  have hn : 0 ≤ mass (old m s) := Finset.sum_nonneg fun x _ ↦ old_nonneg m hm s x
  have ha := abs_mass_sub_le (m s t) (fun x ↦ g s t * old m s x)
  rw [hmass, ← old_mass_mul_canonical m hm ft s t, mul_comm (mass (old m s)),
    ← sub_mul, abs_mul, abs_of_nonneg hn,
    abs_sub_comm (canonical m hm ft s t) (g s t)] at ha
  rw [tv_scale_same _ (old_nonneg m hm s)]
  linarith

/-- Optimizing the private kernel can save at most a factor two, simultaneously for every
player marginal of a given common coupling. -/
theorem gap_le_twice_distance (m : S → T → X → ℝ) (hm) (fx : Law X) (ft : Law T)
    (g : S → Law T) : gap m hm fx ≤ 2 * distance m g := by
  rw [gap_eq_canonical_distance m hm fx ft]
  unfold distance
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  have ht := tv_triangle (m s t) (fun x ↦ g s t * old m s x)
    (fun x ↦ canonical m hm ft s t * old m s x)
  linarith [canonical_movement m hm g ft s t]

end Rows
end QIS
