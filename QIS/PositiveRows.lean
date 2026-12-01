module

public import QIS.Duality

/-! A finite statistical certificate can be chosen with a uniformly positive truthful
conditional value. The change preserves its gain for every common coupling. -/

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Duality

variable {Ω S T O Z : Type} [Fintype Ω] [Fintype S] [Fintype T]
  (P : Information Ω S) {Q : Information Ω T} (o : S → O)
  (v : Ω × S × Z → ℝ) (z₀ : O → Z)

/-- Total source probability of observing a report. -/
def reportMass (r : O) : ℝ := by
  classical exact ∑ ω, ∑ s, if o s = r then P.weight ω s else 0

def bestValue (r : O) := sourceRowValue P o v r (z₀ r)

def rowOffset (r : O) : ℝ := if bestValue P o v z₀ r = 0 then 1/2 else 0

/-- Replace a row with zero best value by a constant bounded test. -/
def liftRow (y : Ω × S × Z) : ℝ :=
  if bestValue P o v z₀ (o y.2.1) = 0 then 1/2 else v y

theorem reportMass_nonneg (r : O) : 0 ≤ reportMass P o r := by
  classical
  apply Finset.sum_nonneg; intro ω _
  apply Finset.sum_nonneg; intro s _
  split <;> first | apply P.nonneg | rfl

theorem sourceRowValue_nonneg (hv : ∀ y, 0 ≤ v y) (r : O) (z : Z) :
    0 ≤ sourceRowValue P o v r z := by
  classical
  apply Finset.sum_nonneg; intro ω _
  apply Finset.sum_nonneg; intro s _
  apply mul_nonneg _ (hv _)
  split <;> first | apply P.nonneg | rfl

theorem liftRow_bounded (hv : ∀ y, v y ∈ Set.Icc 0 1) (y : Ω × S × Z) :
    liftRow P o v z₀ y ∈ Set.Icc 0 1 := by
  unfold liftRow
  split
  · constructor <;> norm_num
  · exact hv y

variable (hv : ∀ y, 0 ≤ v y)
  (hb : ∀ r z, sourceRowValue P o v r z ≤ sourceRowValue P o v r (z₀ r))
include hv hb

private theorem liftRow_on_support (ω : Ω) (s : S) (z : Z) (hs : P.weight ω s ≠ 0) :
    liftRow P o v z₀ (ω,s,z) = v (ω,s,z) + rowOffset P o v z₀ (o s) := by
  classical
  by_cases hz : bestValue P o v z₀ (o s) = 0
  · have h0 : sourceRowValue P o v (o s) z = 0 :=
      le_antisymm ((hb (o s) z).trans (le_of_eq hz)) (sourceRowValue_nonneg P o v hv _ _)
    let f (a : Ω) (b : S) := (if o b = o s then P.weight a b else 0) * v (a,b,z)
    have hnn (a b) : 0 ≤ f a b := by
      dsimp [f]; apply mul_nonneg _ (hv _); split <;> first | apply P.nonneg | rfl
    have hsum : (∑ a, ∑ b, f a b) = 0 := h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      Finset.sum_nonneg (fun b _ ↦ hnn a b))).mp hsum ω (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hnn ω b)).mp h1 s (Finset.mem_univ _)
    have hp : P.weight ω s * v (ω,s,z) = 0 := by simpa [f] using h2
    simp [liftRow,rowOffset,hz,(mul_eq_zero.mp hp).resolve_left hs]
  · simp [liftRow,rowOffset,hz]

theorem liftRow_value (r : O) (z : Z) :
    sourceRowValue P o (liftRow P o v z₀) r z = sourceRowValue P o v r z +
      reportMass P o r * rowOffset P o v z₀ r := by
  classical
  simp only [sourceRowValue,reportMass,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _
  apply Finset.sum_congr rfl; intro s _
  by_cases hr : o s = r
  · by_cases hs : P.weight ω s = 0
    · simp [hr,hs]
    · simp only [liftRow_on_support P o v z₀ hv hb ω s z hs,hr,mul_add]
  · simp [hr]

theorem liftRow_gain (C : Coupling P Q) (n : T → Z) :
    decisionGain C o n (liftRow P o v z₀) z₀ = decisionGain C o n v z₀ := by
  classical
  have hc (ω s t z) :
      C.weight ω s t * liftRow P o v z₀ (ω,s,z) = C.weight ω s t * v (ω,s,z) +
        C.weight ω s t * rowOffset P o v z₀ (o s) := by
    by_cases hs : P.weight ω s = 0
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ C.nonneg ω s t)).mp
        ((C.left ω s).trans hs) t (Finset.mem_univ t)
      simp [h0]
    · rw [liftRow_on_support P o v z₀ hv hb ω s z hs,mul_add]
  have hp (ω s z) :
      P.weight ω s * liftRow P o v z₀ (ω,s,z) = P.weight ω s * v (ω,s,z) +
        P.weight ω s * rowOffset P o v z₀ (o s) := by
    by_cases h : P.weight ω s = 0
    · simp [h]
    · rw [liftRow_on_support P o v z₀ hv hb ω s z h,mul_add]
  simp only [decisionGain,hc,hp,Finset.sum_add_distrib,← Finset.sum_mul,C.left]
  ring

/-- Positive normalized lower bound on truthful payoff, with a harmless choice on null rows. -/
def floorValue (r : O) : ℝ :=
  if reportMass P o r = 0 ∨ bestValue P o v z₀ r = 0 then 1/2
  else bestValue P o v z₀ r / reportMass P o r

omit hb in
theorem floorValue_pos (r : O) : 0 < floorValue P o v z₀ r := by
  unfold floorValue
  split_ifs with h
  · norm_num
  · push Not at h
    exact div_pos (lt_of_le_of_ne (sourceRowValue_nonneg P o v hv _ _) h.2.symm)
      (lt_of_le_of_ne (reportMass_nonneg P o r) h.1.symm)

theorem floorValue_le_row (r : O) :
    reportMass P o r * floorValue P o v z₀ r ≤ sourceRowValue P o (liftRow P o v z₀) r (z₀ r) := by
  rw [liftRow_value P o v z₀ hv hb]
  change _ ≤ bestValue P o v z₀ r + _
  by_cases hm : reportMass P o r = 0
  · simp only [hm,zero_mul,add_zero]
    exact sourceRowValue_nonneg P o v hv _ _
  by_cases h : bestValue P o v z₀ r = 0
  · simp [floorValue,rowOffset,h]
  · simp [floorValue,rowOffset,hm,h,mul_div_cancel₀]

end QIS.Duality
