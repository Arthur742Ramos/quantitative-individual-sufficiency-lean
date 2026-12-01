module

public import QIS.Duality

/-!
# Repair of a projected experiment and the single-agent comparison

The old report's conditional distribution in each retained column keeps its original
composition. Mass removed from columns in surplus fills exactly the columns in deficit.
-/

@[expose] public noncomputable section

namespace QIS.SingleAgent

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Adjust a nonnegative matrix to prescribed column masses with the same total, keeping
its row sums. The absolute movement in every column equals the absolute change of its
marginal. Both fallback laws may be arbitrary on null conditionings. -/
theorem matrix_repair (a : X → Y → ℝ) (b : Y → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (hb : ∀ y, 0 ≤ b y) (ht : (∑ x, ∑ y, a x y) = ∑ y, b y) (fx : Law X) (fy : Law Y) :
    ∃ c : X → Y → ℝ, (∀ x y, 0 ≤ c x y) ∧
      (∀ x, ∑ y, c x y = ∑ y, a x y) ∧ (∀ y, ∑ x, c x y = b y) ∧
      ∀ y, (∑ x, |c x y - a x y|) = |b y - ∑ x, a x y| := by
  let col (y) := ∑ x, a x y
  let stay (y) := min (col y) (b y)
  let excess (y) := col y - stay y
  let deficit (y) := b y - stay y
  have hncol (y) : 0 ≤ col y := sum_nonneg fun x _ => ha x y
  have hstay (y) : 0 ≤ stay y := le_min (hncol y) (hb y)
  have hexc (y) : 0 ≤ excess y := sub_nonneg.mpr (min_le_left ..)
  have hdef (y) : 0 ≤ deficit y := sub_nonneg.mpr (min_le_right ..)
  let p y := conditional (fun x => a x y) (fun x => ha x y) fx
  let q := conditional deficit hdef fy
  let out (x) := ∑ y, excess y * p y x
  let c x y := stay y * p y x + out x * q y
  have horig (x y) : col y * p y x = a x y := mass_mul_conditional _ _ _ _
  have hsump (y) : ∑ x, p y x = 1 := (p y).sum_one
  have hsumq : ∑ y, q y = 1 := q.sum_one
  have hout (x) : 0 ≤ out x := sum_nonneg fun y _ => mul_nonneg (hexc y) ((p y).nonneg x)
  have houtsum : (∑ x, out x) = ∑ y, deficit y := by
    unfold out
    rw [sum_comm]
    simp only [← mul_sum, hsump, mul_one, excess, deficit, sum_sub_distrib]
    exact congrArg (fun z => z - ∑ y, stay y) (sum_comm.trans ht)
  have hfill (y) : ∑ x, out x * q y = deficit y := by
    rw [← sum_mul, houtsum]
    exact mass_mul_conditional deficit hdef fy y
  have hcol (y) : ∑ x, c x y = b y := by
    simp only [c, sum_add_distrib, ← mul_sum, hsump, mul_one, hfill, deficit, add_sub_cancel]
  refine ⟨c, fun x y => add_nonneg (mul_nonneg (hstay y) ((p y).nonneg x))
    (mul_nonneg (hout x) (q.nonneg y)), ?_, hcol, ?_⟩
  · intro x
    change (∑ y, (stay y * p y x + out x * q y)) = _
    rw [sum_add_distrib, ← mul_sum, hsumq, mul_one]
    change (∑ y, stay y * p y x) + (∑ y, excess y * p y x) = _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [← add_mul]
    simpa [excess] using horig x y
  · intro y
    change (∑ x, |c x y - a x y|) = |b y - col y|
    by_cases h : col y ≤ b y
    · have hinc (x) : a x y ≤ c x y := by
        have heq : stay y * p y x = a x y := by simpa [stay, h] using horig x y
        exact le_add_of_nonneg_right (mul_nonneg (hout x) (q.nonneg y)) |>.trans_eq
          (show a x y + out x * q y = c x y by simp [c, heq])
      simp only [abs_of_nonneg (sub_nonneg.mpr (hinc _)), abs_of_nonneg (sub_nonneg.mpr h),
        sum_sub_distrib, hcol]
      rfl
    · have h' : b y ≤ col y := (le_of_not_ge h)
      have hz : deficit y = 0 := by simp [deficit, stay, h']
      have hdecr (x) : c x y ≤ a x y := by
        have hz' := (sum_eq_zero_iff_of_nonneg
          (fun x _ => mul_nonneg (hout x) (q.nonneg y))).mp ((hfill y).trans hz) x (mem_univ x)
        unfold c
        rw [hz', add_zero, ← horig x y]
        exact mul_le_mul_of_nonneg_right (min_le_left ..) ((p y).nonneg x)
      simp only [abs_of_nonpos (sub_nonpos.mpr (hdecr _)), abs_of_nonpos (sub_nonpos.mpr h'),
        neg_sub, sum_sub_distrib, hcol]
      rfl

section Experiment

variable {Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T]

/-- Target state/signal masses minus the old experiment followed by a garbling. -/
def projected (P : Information Ω S) (Q : Information Ω T) (g : S → T → ℝ) (y : Ω × T) : ℝ :=
  Q.weight y.1 y.2 - ∑ s, P.weight y.1 s * g s y.2

private theorem signals_nonempty (P : Information Ω S) : Nonempty S := by
  by_contra h
  have : IsEmpty S := ⟨fun s => h ⟨s⟩⟩
  have hp := P.total
  simp at hp

/-- Repair every state separately. Common priors ensure the condition for the matrix
lemma even at zero-prior states. The lifted and projected TV costs agree column by column. -/
theorem experiment_repair (P : Information Ω S) (Q : Information Ω T) (hpq : P.prior = Q.prior)
    (g : S → Law T) :
    ∃ C : Coupling P Q, ∀ ω t,
      (∑ s, |C.weight ω s t - P.weight ω s * g s t|) =
        |projected P Q (fun s => (g s).weight) (ω,t)| := by
  let fx := point (Classical.choice (signals_nonempty P))
  let fy := point (Classical.choice (signals_nonempty Q))
  have hrows (ω s) : ∑ t, P.weight ω s * g s t = P.weight ω s := by
    rw [← mul_sum, show (∑ t, g s t) = 1 from (g s).sum_one, mul_one]
  have htot (ω) : (∑ s, ∑ t, P.weight ω s * g s t) = ∑ t, Q.weight ω t := by
    simpa only [hrows, Information.prior, mass] using congrFun hpq ω
  choose c hn hl hr ha using fun ω => matrix_repair
    (fun s t => P.weight ω s * g s t) (Q.weight ω) (fun s t => mul_nonneg (P.nonneg ω s)
      ((g s).nonneg t)) (Q.nonneg ω) (htot ω) fx fy
  exact ⟨⟨c, hn, fun ω s => (hl ω s).trans (hrows ω s), hr⟩, ha⟩

/-- A bounded one-person statistical decision problem witnessing the distance to
garblings. The chosen original decision maximizes utility at each source signal. -/
theorem projected_certificate (P : Information Ω S) (Q : Information Ω T) :
    ∃ g : S → Law T, ∃ v : Ω × T → ℝ, ∃ z₀ : S → T,
      (∀ y, v y ∈ Set.Icc 0 1) ∧
      (∀ s z, (∑ ω, P.weight ω s * v (ω,z)) ≤ ∑ ω, P.weight ω s * v (ω,z₀ s)) ∧
      tv (projected P Q (fun s => (g s).weight)) 0 ≤
        (∑ ω, ∑ t, Q.weight ω t * v (ω,t)) - ∑ ω, ∑ s, P.weight ω s * v (ω,z₀ s) := by
  classical
  let D := Set.univ.pi (fun _ : S => Duality.weightSimplex T)
  let F (w : S → T → ℝ) : Duality.Residual (fun _ : Unit => Ω × T) := fun _ => projected P Q w
  have hD : Convex ℝ D := convex_pi fun _ _ => Duality.convex_weightSimplex
  have hcomp : IsCompact D := isCompact_univ_pi fun _ => Duality.isCompact_weightSimplex
  let ft := point (Classical.choice (signals_nonempty Q))
  have hne : D.Nonempty := ⟨fun _ => ft.weight, fun _ _ => ⟨ft.nonneg, ft.sum_one⟩⟩
  have hc : Convex ℝ (F '' D) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • w, hD hu hw ha hb hab, ?_⟩
    funext _ y
    change Q.weight y.1 y.2 - (∑ s, P.weight y.1 s * (a * u s y.2 + b * w s y.2)) =
      a * (Q.weight y.1 y.2 - ∑ s, P.weight y.1 s * u s y.2) +
      b * (Q.weight y.1 y.2 - ∑ s, P.weight y.1 s * w s y.2)
    simp only [mul_add, mul_left_comm (P.weight _ _), sum_add_distrib, ← mul_sum]
    linear_combination -(Q.weight y.1 y.2) * hab
  have hzero (w) (hw : w ∈ D) : ∑ y, projected P Q w y = 0 := by
    have hrow (ω) : (∑ t, ∑ s, P.weight ω s * w s t) = ∑ s, P.weight ω s := by
      rw [sum_comm]
      simp only [← mul_sum, fun s => (hw s (Set.mem_univ _)).2, mul_one]
    simp only [projected, Fintype.sum_prod_type, sum_sub_distrib, Q.total, hrow, P.total, sub_self]
  obtain ⟨_, ⟨w, hw, rfl⟩, p, test, hv, hbound⟩ := Duality.common_test_certificate (F '' D)
    (hne.image F) hc (hcomp.image (by unfold F projected; fun_prop))
    (fun _ ⟨w, hw, heq⟩ => heq ▸ fun _ => hzero w hw)
  let g (s) : Law T := ⟨w s, (hw s (Set.mem_univ _)).1, (hw s (Set.mem_univ _)).2⟩
  let v := test ()
  have hT : Nonempty T := signals_nonempty Q
  have opt (s) : ∃ z₀, ∀ z : T, (∑ ω, P.weight ω s * v (ω,z)) ≤
      ∑ ω, P.weight ω s * v (ω,z₀) := by
    obtain ⟨z₀, _, hz⟩ := univ.exists_max_image (fun z => ∑ ω, P.weight ω s * v (ω,z)) univ_nonempty
    exact ⟨z₀, fun z => hz z (mem_univ z)⟩
  choose z₀ hz using opt
  refine ⟨g, v, z₀, hv (), hz, ?_⟩
  let z (s) := (point (z₀ s)).weight
  have hzin : z ∈ D := fun s _ => ⟨(point _).nonneg, (point _).sum_one⟩
  have hfirst : tv (projected P Q (fun s => (g s).weight)) 0 ≤ Duality.maxTV (F w) :=
    le_sup' (s := univ) (fun j => tv (F w j) 0) (mem_univ ())
  have hone : p () = 1 := by simpa [mass] using p.sum_one
  have hfinal := hfirst.trans (hbound _ ⟨z, hzin, rfl⟩).1
  have hev (ω) : (∑ t, (∑ s, P.weight ω s * z s t) * v (ω,t)) =
      ∑ s, P.weight ω s * v (ω,z₀ s) := by
    simp only [z, point, mul_ite, mul_one, mul_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  simpa only [F, v, Fintype.sum_unique, hone, one_mul, projected, Fintype.sum_prod_type, sub_mul,
    sum_sub_distrib, hev] using hfinal

end Experiment

section Reindex

variable {I Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T]
  {Old New : I → Type*} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]

/-- Transport a law along a bijective coding of its signals. -/
def reindexLaw {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : Law A) :
    Law B where
  weight t := p (e.symm t)
  nonneg t := p.nonneg (e.symm t)
  sum_one := (e.symm.sum_comp p.weight).trans p.sum_one

private theorem equiv_fiber {A B : Type*} [Fintype A] [DecidableEq B] (e : A ≃ B)
    (f : A → ℝ) (b : B) : (∑ a, if e a = b then f a else 0) = f (e.symm b) := by
  classical
  rw [sum_eq_single (e.symm b)]
  · simp
  · intro a _ h
    simp [show e a ≠ b from fun he => h (e.injective (he.trans (e.apply_symm_apply b).symm))]
  · simp

/-- If every player observes its entire signal profile through a bijection, the repaired
coupling and the reindexed garbling have the projected cost for every player. -/
theorem repaired_distance {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)
    (o : (i : I) → S ≃ Old i) (n : (i : I) → T ≃ New i) (g : S → Law T)
    (hm : ∀ ω t, (∑ s, |C.weight ω s t - P.weight ω s * g s t|) =
      |projected P Q (fun s => (g s).weight) (ω,t)|) (i : I) :
    Rows.distance (C.rows (o i) (n i)) (fun r => reindexLaw (n i) (g ((o i).symm r))) =
      tv (projected P Q (fun s => (g s).weight)) 0 := by
  let gs (j : I) (r : Old j) := reindexLaw (n j) (g ((o j).symm r))
  let k := Duality.informationResidual P (fun j => (o j)) (fun j => (n j))
    (C.weight, fun j r => (gs j r).weight)
  change Rows.distance _ (gs i) = _
  rw [Duality.rows_distance_eq_residual C (fun j => (o j)) (fun j => (n j)) gs i]
  change tv (k i) 0 = _
  have heq (ω s z) : k i (ω,s,z) =
      C.weight ω s ((n i).symm z) - P.weight ω s * g s ((n i).symm z) := by
    classical
    simp [k, Duality.informationResidual, gs, reindexLaw, equiv_fiber]
  have hrow (ω) : (∑ s, ∑ z, |k i (ω,s,z)|) =
      ∑ t, |projected P Q (fun s => (g s).weight) (ω,t)| := by
    rw [sum_comm]
    simp_rw [heq, hm]
    exact (n i).symm.sum_comp (fun t : T => |projected P Q (fun s => (g s).weight) (ω,t)|)
  simp only [tv, Pi.zero_apply, sub_zero, Fintype.sum_prod_type, hrow]

end Reindex

section Operational

variable {I Ω S T : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Ω] [Fintype S]
  [Fintype T] {Old New : I → Type} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (P : Information Ω S) (Q : Information Ω T)

private theorem expected_point {A : Type} [Fintype A] (a : A) (f : A → ℝ) :
    Rows.expected (point a) f = f a := by
  classical
  simp [Rows.expected, point, ite_mul]

private theorem expected_const {A : Type} [Fintype A] (p : Law A) (r : ℝ) :
    Rows.expected p (fun _ => r) = r := by
  rw [Rows.expected, ← sum_mul, show (∑ a, p a) = 1 from p.sum_one, one_mul]

private theorem payoff_by_outcome {A : Type} [Fintype A] (σ : Ω → S → Law A) (f : Ω → A → ℝ) :
    payoff P σ (fun ω _ => f ω) =
      ∑ ω, ∑ a, (∑ s, P.weight ω s * σ ω s a) * f ω a := by
  simp only [payoff, Rows.expected, mul_sum, ← mul_assoc, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Nonempty I] in
/-- A finite decision game admits one obedient source rule such that every exact
reproducer has regret at least `eta`. Each player's witness ignores its recommendation
and chooses the target signal decoded from its own observation. -/
theorem attaining_certificate_of_equiv (o : (i : I) → S ≃ Old i) (n : (i : I) → T ≃ New i)
    (hpq : P.prior = Q.prior) :
    ∃ G : Game I Ω (fun _ => T), ∃ σ : Ω → S → Law (I → T),
      G.Obedient (fun i => (o i)) P σ ∧ ∀ τ, Comparison.sameOutcome P Q σ τ → ∀ i,
        Comparison.eta P Q (fun j => (o j)) (fun j => (n j)) ≤
          G.deviate (fun j => (n j)) Q τ i (fun z _ => (n i).symm z) - G.follow Q τ i := by
  classical
  obtain ⟨g, v, z₀, hv, hbest, htest⟩ := projected_certificate P Q
  obtain ⟨C, hrepair⟩ := experiment_repair P Q hpq g
  let D := tv (projected P Q (fun s => (g s).weight)) 0
  have hfree : D ∈ Comparison.free P Q (fun i => (o i)) (fun i => (n i)) :=
    ⟨tv_nonneg _ _, C, fun i r => reindexLaw (n i) (g ((o i).symm r)),
      fun i => (repaired_distance C o n g hrepair i).le⟩
  have hη : Comparison.eta P Q (fun i => (o i)) (fun i => (n i)) ≤ D :=
    csInf_le ⟨0, fun _ h => h.1⟩ hfree
  let G : Game I Ω (fun _ => T) := ⟨fun i ω a => v (ω, a i), fun i ω a => hv (ω,a i)⟩
  let σ (_ : Ω) (s : S) : Law (I → T) := point (fun _ => z₀ s)
  have hob : G.Obedient (fun i => (o i)) P σ := by
    intro i r d
    simp only [σ, expected_point, G, Function.update_self, Fintype.sum_prod_type]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro s _
    by_cases hs : o i s = r
    · simpa [hs] using hbest s (d (z₀ s))
    · simp [hs]
  refine ⟨G, σ, hob, fun τ hsame i => ?_⟩
  let d : New i → T → T := fun z _ => (n i).symm z
  have hd : G.deviate (fun j => (n j)) Q τ i d = ∑ ω, ∑ t, Q.weight ω t * v (ω,t) := by
    simp only [Game.deviate, payoff, G, d, Function.update_self, Equiv.symm_apply_apply, expected_const]
  have hf : G.follow Q τ i = ∑ ω, ∑ s, P.weight ω s * v (ω,z₀ s) := by
    calc
      _ = payoff Q τ (fun ω _ a => v (ω,a i)) := rfl
      _ = payoff P σ (fun ω _ a => v (ω,a i)) := by
        rw [payoff_by_outcome Q, payoff_by_outcome P]
        exact sum_congr rfl fun ω _ => sum_congr rfl fun a _ =>
          congrArg (fun z => z * v (ω, a i)) (hsame ω a)
      _ = _ := by simp only [payoff, σ, expected_point]
  change Comparison.eta P Q _ _ ≤ G.deviate _ Q τ i d - G.follow Q τ i
  rw [hd, hf]
  exact hη.trans htest

/-- Bijective observation codings of the full profiles suffice for the decision-test
lower bound. In particular this covers the coordinate observations of one player. -/
theorem eta_le_R_of_equiv (o : (i : I) → S ≃ Old i) (n : (i : I) → T ≃ New i)
    (hpq : P.prior = Q.prior) :
    Comparison.eta P Q (fun i => (o i)) (fun i => (n i)) ≤
      Comparison.R P Q (fun i => (o i)) (fun i => (n i)) := by
  classical
  have : Nonempty T := signals_nonempty Q
  let t := Classical.arbitrary T
  let seed := independentCoupling P Q hpq (point t)
  obtain ⟨e, he⟩ := Comparison.free_nonempty P Q (fun i => (o i)) (fun i => (n i))
    (fun i => point (n i t)) seed
  apply le_csInf ⟨e, Comparison.free_to_operational P Q _ _ he⟩
  obtain ⟨G, σ, hσ, hgain⟩ := attaining_certificate_of_equiv P Q o n hpq
  intro b hb
  obtain ⟨τ, hout, hreg⟩ := hb.2 (fun _ => T) G σ hσ
  let i := Classical.arbitrary I
  exact (hgain τ hout i).trans (hreg i _)

/-- With a single player its own coordinate determines the full dependent profile. -/
def ownEquiv [Subsingleton I] (A : I → Type) (i : I) : ((j : I) → A j) ≃ A i where
  toFun f := f i
  invFun a j := cast (congrArg A (Subsingleton.elim i j)) a
  left_inv f := funext fun j => by cases Subsingleton.elim i j; rfl
  right_inv _ := rfl

/-- The statistical lower bound holds for every finite one-player game environment with
a common prior. Both observation maps are the actual private coordinate projections. -/
theorem eta_le_R [Subsingleton I]
    (P : Information Ω ((i : I) → Old i)) (Q : Information Ω ((i : I) → New i))
    (hpq : P.prior = Q.prior) :
    Comparison.eta P Q (fun i s => s i) (fun i t => t i) ≤
      Comparison.R P Q (fun i s => s i) (fun i t => t i) :=
  eta_le_R_of_equiv P Q (ownEquiv Old) (ownEquiv New) hpq

end Operational

end QIS.SingleAgent
