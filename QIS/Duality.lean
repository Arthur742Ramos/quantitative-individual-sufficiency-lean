module

public import QIS.Comparison
public import Mathlib.Topology.Sion

/-!
# One dual test for a common feasible residual

The maximizing player may randomize over players. Its finite-dimensional action is a
probability vector and a test bounded by the corresponding probability in each coordinate.
The resulting pairing is bilinear, including at zero player weights.
-/

@[expose] public noncomputable section

namespace QIS.Duality

open Finset

variable {I : Type*} [Fintype I] {X : I → Type*}

abbrev Residual (X : I → Type*) := (i : I) → X i → ℝ

abbrev WeightedTest (X : I → Type*) := (I → ℝ) × Residual X

/-- Probability weights on a finite set, in the ambient real vector space. -/
def weightSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem weight_le_one {p : I → ℝ} (hp : p ∈ weightSimplex I) (i : I) :
    p i ≤ 1 := hp.2 ▸ single_le_sum (fun j _ => hp.1 j) (mem_univ i)

private theorem weights_closed : IsClosed (weightSimplex I) := by
  have h : IsClosed {p : I → ℝ | ∀ i, 0 ≤ p i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h.inter (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_weightSimplex : IsCompact (weightSimplex I) :=
  (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset weights_closed
    (fun _ hp => ⟨hp.1, weight_le_one hp⟩)

theorem convex_weightSimplex : Convex ℝ (weightSimplex I) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, hu.2, hv.2, mul_one] using hab

private theorem single_weight [DecidableEq I] (i : I) :
    (fun j => if i = j then (1 : ℝ) else 0) ∈ weightSimplex I := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : i = j <;> simp [h]

/-- Perspective constraints for a randomized choice of player and bounded test. -/
def testSet (X : I → Type*) : Set (WeightedTest X) :=
  {w | w.1 ∈ weightSimplex I ∧ 0 ≤ w.2 ∧ ∀ i x, w.2 i x ≤ w.1 i}

/-- The primal objective is a maximum over players, with the probability normalization
`TV(p,q) = ½ ‖p-q‖₁`. -/
def maxTV [Nonempty I] [∀ i, Fintype (X i)] (k : Residual X) : ℝ :=
  univ.sup' univ_nonempty fun i => tv (k i) 0

private def pairing [∀ i, Fintype (X i)] (k : Residual X) (w : WeightedTest X) : ℝ :=
  ∑ i, ∑ x, k i x * w.2 i x

private theorem tests_nonempty [Nonempty I] : (testSet X).Nonempty := by
  classical
  let j := Classical.arbitrary I
  exact ⟨(_, 0), single_weight j, le_rfl, fun i _ => (single_weight j).1 i⟩

private theorem tests_convex : Convex ℝ (testSet X) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_weightSimplex hu.1 hv.1 ha hb hab, ?_, ?_⟩
  · intro i x
    exact add_nonneg (mul_nonneg ha (hu.2.1 i x)) (mul_nonneg hb (hv.2.1 i x))
  · intro i x
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.2.2 i x) ha)
      (mul_le_mul_of_nonneg_left (hv.2.2 i x) hb)

private theorem tests_compact : IsCompact (testSet X) := by
  have h₁ : IsClosed {w : WeightedTest X | w.1 ∈ weightSimplex I} :=
    weights_closed.preimage continuous_fst
  have h₂ : IsClosed {w : WeightedTest X | 0 ≤ w.2} :=
    isClosed_Ici.preimage continuous_snd
  have h₃ : IsClosed {w : WeightedTest X | ∀ i x, w.2 i x ≤ w.1 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x =>
      isClosed_le (by fun_prop) (by fun_prop)
  apply (isCompact_weightSimplex.prod (isCompact_Icc (a := (0 : Residual X)) (b := 1))).of_isClosed_subset
    (h₁.inter (h₂.inter h₃))
  exact fun w hw => ⟨hw.1, hw.2.1, fun i x => (hw.2.2 i x).trans
    (weight_le_one hw.1 i)⟩

private theorem pairing_left [∀ i, Fintype (X i)] (a b : ℝ) (u v : Residual X) (w : WeightedTest X) :
    pairing (a • u + b • v) w = a * pairing u w + b * pairing v w := by
  simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem pairing_right [∀ i, Fintype (X i)] (k : Residual X) (a b : ℝ) (u v : WeightedTest X) :
    pairing k (a • u + b • v) = a * pairing k u + b * pairing k v := by
  change (∑ i, ∑ x, k i x * (a * u.2 i x + b * v.2 i x)) = _
  simp only [pairing, mul_add, mul_left_comm (k _ _), Finset.sum_add_distrib, ← Finset.mul_sum]

private def focus [DecidableEq I] (k : Residual X) (i : I) : WeightedTest X :=
  (fun j => if i = j then 1 else 0,
   fun j x => if i = j then (if 0 < k j x then 1 else 0) else 0)

private theorem focus_mem [DecidableEq I] (k : Residual X) (i : I) :
    focus k i ∈ testSet X := by
  refine ⟨single_weight i, ?_, ?_⟩
  · intro j x
    simp only [focus, Pi.zero_apply]
    split_ifs <;> norm_num
  · intro j x
    simp only [focus]
    split_ifs <;> norm_num

private theorem pairing_focus [DecidableEq I] [∀ i, Fintype (X i)] (k : Residual X) (i : I)
    (hz : ∑ x, k i x = 0) : pairing k (focus k i) = tv (k i) 0 := by
  unfold pairing
  rw [sum_eq_single i]
  · have hm : mass (k i) = mass (0 : X i → ℝ) := by simpa [mass] using hz
    simpa [focus, mul_ite] using positive_indicator_attains (k i) 0 hm
  · intro j _ hji
    simp [focus, hji.symm]
  · simp

private theorem unscale [∀ i, Fintype (X i)] {w : WeightedTest X} (hw : w ∈ testSet X) :
    ∃ v : Residual X, (∀ i x, v i x ∈ Set.Icc 0 1) ∧
      ∀ k, pairing k w = ∑ i, w.1 i * ∑ x, k i x * v i x := by
  let v : Residual X := fun i x => w.2 i x / w.1 i
  have hmul (i) (x) : w.1 i * v i x = w.2 i x := by
    by_cases hi : w.1 i = 0
    · have hzero : w.2 i x = 0 := le_antisymm (hi ▸ hw.2.2 i x) (hw.2.1 i x)
      simp [hi, hzero]
    · exact mul_div_cancel₀ _ hi
  refine ⟨v, ?_, fun k => ?_⟩
  · intro i x
    refine ⟨div_nonneg (hw.2.1 i x) (hw.1.1 i), ?_⟩
    by_cases h : w.1 i = 0
    · simp [v, h]
    · exact (div_le_one (lt_of_le_of_ne (hw.1.1 i) (Ne.symm h))).mpr (hw.2.2 i x)
  · simp only [pairing, Finset.mul_sum, mul_left_comm (w.1 _), hmul]

private theorem weighted_bound [Nonempty I] [∀ i, Fintype (X i)] (k : Residual X) (hz : ∀ i, ∑ x, k i x = 0)
    (p : I → ℝ) (hp : p ∈ weightSimplex I) (v : Residual X)
    (hv : ∀ i x, v i x ∈ Set.Icc 0 1) :
    (∑ i, p i * ∑ x, k i x * v i x) ≤ maxTV k := by
  have hb (i) : (∑ x, k i x * v i x) ≤ maxTV k := by
    have hm : mass (k i) = mass (0 : X i → ℝ) := by simpa [mass] using hz i
    have h := test_bound (k i) 0 (v i) hm (fun x => (hv i x).1) (fun x => (hv i x).2)
    exact (by simpa using h : (∑ x, k i x * v i x) ≤ tv (k i) 0).trans
      (le_sup' (s := univ) (fun j => tv (k j) 0) (mem_univ i))
  calc
    _ ≤ ∑ i, p i * maxTV k := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp.1 i)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

/-- One normalized test simultaneously certifies every feasible common residual. The
first witness minimizes the maximum player TV. Applying the two inequalities at this
witness gives equality; the same tests and player weights work throughout `K`. -/
theorem common_test_certificate [Nonempty I] [∀ i, Fintype (X i)] (K : Set (Residual X)) (hne : K.Nonempty)
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hzero : ∀ k ∈ K, ∀ i, ∑ x, k i x = 0) :
    ∃ k₀ ∈ K, ∃ p : Law I, ∃ v : Residual X,
      (∀ i x, v i x ∈ Set.Icc 0 1) ∧ ∀ k ∈ K,
        maxTV k₀ ≤ (∑ i, p i * ∑ x, k i x * v i x) ∧
        (∑ i, p i * ∑ x, k i x * v i x) ≤ maxTV k := by
  classical
  have hleft (w : WeightedTest X) : ConvexOn ℝ K (fun k => pairing k w) :=
    ⟨hconv, fun u _ v _ a b _ _ _ => (pairing_left a b u v w).le⟩
  have hright (k : Residual X) : ConcaveOn ℝ (testSet X) (pairing k) :=
    ⟨tests_convex, fun u _ v _ a b _ _ _ => (pairing_right k a b u v).ge⟩
  obtain ⟨k₀, hk₀, w, hw, hs⟩ := Sion.exists_isSaddlePointOn (f := pairing)
    hne hconv hcomp
    (fun w _ => (by unfold pairing; fun_prop : Continuous (fun k : Residual X => pairing k w)
      ).continuousOn.lowerSemicontinuousOn)
    (fun w _ => (hleft w).quasiconvexOn) tests_convex tests_nonempty tests_compact
    (fun k _ => (by unfold pairing; fun_prop : Continuous (pairing k)
      ).continuousOn.upperSemicontinuousOn)
    (fun k _ => (hright k).quasiconcaveOn)
  obtain ⟨v, hv, heval⟩ := unscale hw
  refine ⟨k₀, hk₀, ⟨w.1, hw.1.1, hw.1.2⟩, v, hv, fun k hk =>
    ⟨?_, weighted_bound k (hzero k hk) _ hw.1 v hv⟩⟩
  change maxTV k₀ ≤ ∑ i, w.1 i * ∑ x, k i x * v i x
  rw [← heval]
  apply sup'_le
  intro i _
  rw [← pairing_focus k₀ i (hzero k₀ hk₀ i)]
  exact hs k hk (focus k₀ i) (focus_mem k₀ i)

section Couplings

variable {Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T]
variable {Old New : I → Type*} [∀ i, Fintype (New i)]

private def couplingSet (P : Information Ω S) (Q : Information Ω T) :
    Set (Ω → S → T → ℝ) :=
  {c | 0 ≤ c ∧ (∀ ω s, ∑ t, c ω s t = P.weight ω s) ∧
                    ∀ ω t, ∑ s, c ω s t = Q.weight ω t}

private def kernelSet (Old New : I → Type*) [∀ i, Fintype (New i)] :
    Set ((i : I) → Old i → New i → ℝ) :=
  {g | ∀ i r, g i r ∈ weightSimplex (New i)}

private theorem couplings_compact (P : Information Ω S) (Q : Information Ω T) :
    IsCompact (couplingSet P Q) := by
  have hleft : IsClosed {c : Ω → S → T → ℝ | ∀ ω s, ∑ t, c ω s t = P.weight ω s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ω => isClosed_iInter fun s =>
      isClosed_eq (by fun_prop) continuous_const
  have hright : IsClosed {c : Ω → S → T → ℝ | ∀ ω t, ∑ s, c ω s t = Q.weight ω t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ω => isClosed_iInter fun t =>
      isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (0 : Ω → S → T → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_Ici.inter (hleft.inter hright))
  intro c hc
  refine ⟨hc.1, fun ω s t => ?_⟩
  calc
    c ω s t ≤ ∑ t', c ω s t' := single_le_sum (fun t' _ => hc.1 ω s t') (mem_univ t)
    _ = P.weight ω s := hc.2.1 ω s
    _ ≤ ∑ s', P.weight ω s' := single_le_sum (fun s' _ => P.nonneg ω s') (mem_univ s)
    _ ≤ ∑ ω', ∑ s', P.weight ω' s' := single_le_sum
      (fun ω' _ => sum_nonneg fun s' _ => P.nonneg ω' s') (mem_univ ω)
    _ = 1 := P.total

private theorem couplings_convex (P : Information Ω S) (Q : Information Ω T) :
    Convex ℝ (couplingSet P Q) := by
  intro c hc d hd a b ha hb hab
  refine ⟨fun ω s t => add_nonneg (mul_nonneg ha (hc.1 ω s t)) (mul_nonneg hb (hd.1 ω s t)),
    fun ω s => ?_, fun ω t => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hc.2.1, hd.2.1, ← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hc.2.2, hd.2.2, ← add_mul, hab, one_mul]

omit [Fintype I] in
private theorem kernels_compact : IsCompact (kernelSet Old New) := by
  have hc : IsClosed (kernelSet Old New) := by
    simp only [kernelSet, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun r =>
      weights_closed.preimage (by fun_prop)
  apply (isCompact_Icc (a := (0 : (i : I) → Old i → New i → ℝ)) (b := 1)).of_isClosed_subset hc
  exact fun g hg => ⟨fun i r => (hg i r).1, fun i r => weight_le_one (hg i r)⟩

omit [Fintype I] in
private theorem kernels_convex : Convex ℝ (kernelSet Old New) := by
  intro c hc d hd a b ha hb hab i r
  exact convex_weightSimplex (hc i r) (hd i r) ha hb hab

abbrev Parameters (Ω S T : Type*) (Old New : I → Type*) :=
  (Ω → S → T → ℝ) × ((i : I) → Old i → New i → ℝ)

/-- For each player, subtract the old law followed by that player's stochastic kernel
from the same common coupling marginalized to its new observation. -/
def informationResidual (P : Information Ω S) (o : (i : I) → S → Old i)
    (n : (i : I) → T → New i) (w : Parameters Ω S T Old New) :
    Residual (fun i => Ω × S × New i) := by
  classical
  exact fun i y => (∑ t, if n i t = y.2.2 then w.1 y.1 y.2.1 t else 0) -
    P.weight y.1 y.2.1 * w.2 i (o i y.2.1) y.2.2

omit [Fintype I] [∀ i, Fintype (New i)] in
private theorem residual_continuous (P : Information Ω S) (o : (i : I) → S → Old i)
    (n : (i : I) → T → New i) : Continuous (informationResidual P o n) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro y
  unfold informationResidual
  apply Continuous.sub _ (by fun_prop)
  apply continuous_finsetSum
  intro t _
  by_cases h : n i t = y.2.2 <;> simp [h] <;> fun_prop

omit [Fintype I] [∀ i, Fintype (New i)] in
private theorem residual_affine (P : Information Ω S) (o : (i : I) → S → Old i)
    (n : (i : I) → T → New i) (u v : Parameters Ω S T Old New) (a b : ℝ) :
    informationResidual P o n (a • u + b • v) =
      a • informationResidual P o n u + b • informationResidual P o n v := by
  classical
  funext i y
  change (∑ t, if n i t = y.2.2 then a * u.1 y.1 y.2.1 t + b * v.1 y.1 y.2.1 t else 0) -
      P.weight y.1 y.2.1 * (a * u.2 i (o i y.2.1) y.2.2 + b * v.2 i (o i y.2.1) y.2.2) = _
  have hsum : (∑ t, if n i t = y.2.2 then a * u.1 y.1 y.2.1 t + b * v.1 y.1 y.2.1 t else 0) =
      a * (∑ t, if n i t = y.2.2 then u.1 y.1 y.2.1 t else 0) +
      b * (∑ t, if n i t = y.2.2 then v.1 y.1 y.2.1 t else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : n i t = y.2.2 <;> simp [h]
  rw [hsum]
  simp only [informationResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype I] in
private theorem residual_mass_zero (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (w : Parameters Ω S T Old New)
    (hw : w ∈ couplingSet P Q ×ˢ kernelSet Old New) (i : I) :
    ∑ y, informationResidual P o n w i y = 0 := by
  classical
  simp only [informationResidual, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro ω _
  apply sum_eq_zero
  intro s _
  rw [sum_sub_distrib, ← mul_sum, (hw.2 i (o i s)).2, mul_one, sum_comm]
  simp [hw.1.2.1 ω s]

omit [Fintype I] in
/-- Regrouping by the old private signal identifies the residual norm with the joint-TV
objective used by the private-deviation transport theorem. -/
theorem rows_distance_eq_residual [∀ i, Fintype (Old i)]
    {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i)
    (g : (i : I) → Old i → Law (New i)) (i : I) :
    Rows.distance (C.rows (o i) (n i)) (g i) =
      tv (informationResidual P o n (C.weight, fun j r => (g j r).weight) i) 0 := by
  classical
  let k := informationResidual P o n (C.weight, fun j r => (g j r).weight)
  let m := C.rows (o i) (n i)
  have row (r : Old i) (z : New i) (x : Ω × S) :
      |m r z x - g i r z * Rows.old m r x| / 2 =
        if o i x.2 = r then |k i (x.1, x.2, z)| / 2 else 0 := by
    by_cases h : o i x.2 = r
    · simp [m, k, C.old_rows, Coupling.rows, informationResidual, h, mul_comm]
    · simp [m, C.old_rows, Coupling.rows, h]
  calc
    _ = ∑ r, ∑ z, ∑ x : Ω × S, if o i x.2 = r then |k i (x.1, x.2, z)| / 2 else 0 := by
      change Rows.distance m (g i) = _
      simp only [Rows.distance, tv, sum_div, row]
    _ = ∑ r, ∑ x : Ω × S, ∑ z, if o i x.2 = r then |k i (x.1, x.2, z)| / 2 else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x : Ω × S, ∑ r, ∑ z, if o i x.2 = r then |k i (x.1, x.2, z)| / 2 else 0 := sum_comm
    _ = ∑ x : Ω × S, ∑ z, |k i (x.1, x.2, z)| / 2 := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp
    _ = _ := by simp only [k, tv, Fintype.sum_prod_type, Pi.zero_apply, sub_zero, sum_div]

/-- Attainment and a common dual certificate for the actual coupling and private-kernel
problem. The supplied feasible coupling can be constructed from a common prior using
`independentCoupling`. Each new-signal carrier has an explicit fallback probability law. -/
theorem information_certificate [Nonempty I] (P : Information Ω S) (Q : Information Ω T)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i) (seed : Coupling P Q)
    (fallback : (i : I) → Law (New i)) :
    ∃ C₀ : Coupling P Q, ∃ g₀ : (i : I) → Old i → Law (New i), ∃ p : Law I,
      ∃ v : Residual (fun i => Ω × S × New i), (∀ i y, v i y ∈ Set.Icc 0 1) ∧
      ∀ (C : Coupling P Q) (g : (i : I) → Old i → Law (New i)),
        let k₀ := informationResidual P o n (C₀.weight, fun i r => (g₀ i r).weight)
        let k := informationResidual P o n (C.weight, fun i r => (g i r).weight)
        maxTV k₀ ≤ (∑ i, p i * ∑ y, k i y * v i y) ∧
          (∑ i, p i * ∑ y, k i y * v i y) ≤ maxTV k := by
  let D := couplingSet P Q ×ˢ kernelSet Old New
  let F := informationResidual P o n
  have seed_mem : (seed.weight, fun i (_ : Old i) => (fallback i).weight) ∈ D :=
    ⟨⟨seed.nonneg, seed.left, seed.right⟩, fun i _ => ⟨(fallback i).nonneg, (fallback i).sum_one⟩⟩
  have hD : Convex ℝ D := (couplings_convex P Q).prod kernels_convex
  have hc : Convex ℝ (F '' D) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    exact ⟨a • u + b • v, hD hu hv ha hb hab, residual_affine P o n u v a b⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, p, v, hv, hbound⟩ := common_test_certificate (F '' D)
    (Set.Nonempty.image F ⟨_, seed_mem⟩) hc
    (((couplings_compact P Q).prod kernels_compact).image (residual_continuous P o n))
    (fun _ ⟨w, hw, heq⟩ => heq ▸ residual_mass_zero P Q o n w hw)
  let C₀ : Coupling P Q := ⟨w.1, hw.1.1, hw.1.2.1, hw.1.2.2⟩
  let g₀ (i) (r) : Law (New i) := ⟨w.2 i r, (hw.2 i r).1, (hw.2 i r).2⟩
  refine ⟨C₀, g₀, p, v, hv, fun C g => hbound _ ⟨_, ?_, rfl⟩⟩
  exact ⟨⟨C.nonneg, C.left, C.right⟩, fun i r => ⟨(g i r).nonneg, (g i r).sum_one⟩⟩

/-- The source payoff for a given report row and a single decision, multiplied by that
row's mass. An original signal of probability zero has value zero for every decision. -/
def sourceRowValue {O N : Type*} (P : Information Ω S) (o : S → O)
    (v : Ω × S × N → ℝ) (r : O) (z : N) : ℝ := by
  classical
  exact ∑ ω, ∑ s, (if o s = r then P.weight ω s else 0) * v (ω, s, z)

/-- Test gain from replacing the original signal's decision by the new private signal,
keeping every other report fixed. -/
def decisionGain {O N : Type*} {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : S → O) (n : T → N) (v : Ω × S × N → ℝ) (z₀ : O → N) : ℝ :=
  (∑ ω, ∑ s, ∑ t, C.weight ω s t * v (ω, s, n t)) -
    ∑ ω, ∑ s, P.weight ω s * v (ω, s, z₀ (o s))

omit [Fintype I] in
theorem eval_decision_kernel {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : (i : I) → S → Old i) (n : (i : I) → T → New i)
    (v : Residual (fun i => Ω × S × New i)) (z₀ : (i : I) → Old i → New i) (i : I) :
    (∑ y, informationResidual P o n (C.weight, fun j r => (point (z₀ j r)).weight) i y * v i y) =
      decisionGain C (o i) (n i) (v i) (z₀ i) := by
  classical
  have row (ω : Ω) (s : S) :
      (∑ z, informationResidual P o n (C.weight, fun j r => (point (z₀ j r)).weight) i (ω,s,z) *
        v i (ω,s,z)) =
      (∑ t, C.weight ω s t * v i (ω,s,n i t)) -
        P.weight ω s * v i (ω,s,z₀ i (o i s)) := by
    simp only [informationResidual, point, sub_mul, sum_sub_distrib, sum_mul, ite_mul, zero_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
    simp
  simp only [decisionGain, Fintype.sum_prod_type, row, sum_sub_distrib]

private theorem law_nonempty {A : Type*} [Fintype A] (p : Law A) : Nonempty A := by
  by_contra h
  have : IsEmpty A := ⟨fun a => h ⟨a⟩⟩
  have hp := p.sum_one
  simp [mass] at hp

end Couplings

end QIS.Duality

namespace QIS.Duality

open Finset

variable {I Ω S T : Type} [Fintype I] [Nonempty I] [Fintype Ω] [Fintype S] [Fintype T]
  {Old New : I → Type} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (P : Information Ω S) (Q : Information Ω T)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

private theorem cost_feasible (C : Coupling P Q) (g : (i : I) → Old i → Law (New i)) :
    maxTV (informationResidual P o n (C.weight, fun i r => (g i r).weight)) ∈
      Comparison.free P Q o n := by
  let k := informationResidual P o n (C.weight, fun i r => (g i r).weight)
  have h (i) : tv (k i) 0 ≤ maxTV k := le_sup' (s := univ) (fun j => tv (k j) 0) (mem_univ i)
  exact ⟨(tv_nonneg (k (Classical.arbitrary I)) 0).trans (h _), C, g,
    fun i => (rows_distance_eq_residual C o n g i).le.trans (h i)⟩

/-- The actual common feasible pair attains the statistical infimum, simultaneously across
all players with a single coupling. -/
theorem eta_minimizer (seed : Coupling P Q) (fallback : (i : I) → Law (New i)) :
    ∃ C : Coupling P Q, ∃ g : (i : I) → Old i → Law (New i),
      Comparison.eta P Q o n = maxTV (informationResidual P o n
        (C.weight, fun i r => (g i r).weight)) := by
  obtain ⟨C₀, g₀, p, v, _, h⟩ := information_certificate P Q o n seed fallback
  have hf := cost_feasible P Q o n C₀ g₀
  refine ⟨C₀, g₀, le_antisymm (csInf_le ⟨0, fun _ he => he.1⟩ hf) ?_⟩
  apply le_csInf ⟨_, hf⟩
  rintro e ⟨_, C, g, he⟩
  refine ((h C g).1.trans (h C g).2).trans ?_
  apply sup'_le
  intro i _
  exact (rows_distance_eq_residual C o n g i).ge.trans (he i)

/-- A bounded strategic test, a mixed choice of player and optimal truthful decisions work
against every common coupling. The source decision is optimal at each original private
signal, including zero-mass rows, for the unnormalized source objective. -/
theorem strategic_certificate (seed : Coupling P Q) (fallback : (i : I) → Law (New i)) :
    ∃ p : Law I, ∃ v : Residual (fun i => Ω × S × New i), ∃ z₀ : (i : I) → Old i → New i,
      (∀ i y, v i y ∈ Set.Icc 0 1) ∧
      (∀ i r z, sourceRowValue P (o i) (v i) r z ≤ sourceRowValue P (o i) (v i) r (z₀ i r)) ∧
      ∀ C : Coupling P Q, Comparison.eta P Q o n ≤
        ∑ i, p i * decisionGain C (o i) (n i) (v i) (z₀ i) := by
  classical
  obtain ⟨C₀, g₀, p, v, hv, h⟩ := information_certificate P Q o n seed fallback
  have opt (i : I) (r : Old i) : ∃ z₀, ∀ z,
      sourceRowValue P (o i) (v i) r z ≤ sourceRowValue P (o i) (v i) r z₀ := by
    have : Nonempty (New i) := law_nonempty (fallback i)
    obtain ⟨z₀, _, hb⟩ := univ.exists_max_image (sourceRowValue P (o i) (v i) r) univ_nonempty
    exact ⟨z₀, fun z => hb z (mem_univ z)⟩
  choose z₀ hz using opt
  refine ⟨p, v, z₀, hv, hz, fun C => ?_⟩
  have hcost : Comparison.eta P Q o n ≤ maxTV (informationResidual P o n
      (C₀.weight, fun i r => (g₀ i r).weight)) :=
    csInf_le (s := Comparison.free P Q o n) ⟨0, fun _ he => he.1⟩
      (cost_feasible P Q o n C₀ g₀)
  have test := (h C (fun i r => point (z₀ i r))).1
  simpa only [eval_decision_kernel C o n v z₀] using hcost.trans test

end QIS.Duality
