module

public import QIS.Authentication
public import QIS.Duality
public import QIS.Pushforward

/-! The finite authenticated game, the actual source law of its full action profile, and
the induced coupling of every exact target reproducer. -/

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.Elicitation
open Authentication

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
variable {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
variable {N : ℕ} [NeZero N]

abbrev Profile (S : I → Type) := (i : I) → S i
abbrev Key (S : I → Type) (N : ℕ) (i : I) := S i → Fin N
abbrev Foreign (S : I → Type) (N : ℕ) (i : I) := (j : {j : I // j ≠ i}) → Key S N j.1
abbrev Action (S T : I → Type) (N : ℕ) (i : I) :=
  TaggedDecision (S i) (T i) N × Foreign S N i

instance taggedFintype {R Z : Type} [Fintype R] [Fintype Z] (N : ℕ) :
    Fintype (TaggedDecision R Z N) :=
  Fintype.ofEquiv (R × Fin N × Z)
    ⟨fun x ↦ ⟨x.1,x.2.1,x.2.2⟩, fun a ↦ (a.report,a.tag,a.decision),fun _ ↦ rfl,fun _ ↦ rfl⟩

instance taggedNonempty {R Z : Type} [Nonempty R] [Nonempty Z] (N : ℕ) [NeZero N] :
    Nonempty (TaggedDecision R Z N) :=
  ⟨⟨Classical.choice inferInstance,0,Classical.choice inferInstance⟩⟩

def reports (a : Profile (Action S T N)) : Profile S := fun j ↦ (a j).1.report

def advice (z₀ : (i : I) → S i → T i) (s : Profile S) (K : Profile (Key S N)) :
    Profile (Action S T N) := fun i ↦ (⟨s i,K i (s i),z₀ i (s i)⟩,fun j ↦ K j.1)

def sourceRule (z₀ : (i : I) → S i → T i) (_ : Ω) (s : Profile S) :
    Law (Profile (Action S T N)) := push uniform (advice z₀ s)

variable (ver : I → I) (hne : ∀ i, ver i ≠ i)

def held (i : I) (a : Profile (Action S T N)) : Key S N i :=
  (a (ver i)).2 ⟨i,(hne i).symm⟩

def utility (v : (i : I) → Ω → Profile S → T i → ℝ) (i : I) (ω : Ω)
    (a : Profile (Action S T N)) : ℝ :=
  taggedPayoff (held ver hne i a) (fun r z ↦ v i ω (Function.update (reports a) i r) z) (a i).1

def game (v : (i : I) → Ω → Profile S → T i → ℝ)
    (hv : ∀ i ω s z, v i ω s z ∈ Set.Icc (0:ℝ) 1) : Game I Ω (Action S T N) where
  utility := utility ver hne v
  bounded i ω a := by
    unfold utility taggedPayoff
    split
    · apply hv
    · exact ⟨le_rfl,zero_le_one⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)] [NeZero N] in
@[simp] theorem reports_advice (z₀ : (i : I) → S i → T i) (s : Profile S) (K : Profile (Key S N)) :
    reports (advice z₀ s K) = s := rfl

omit [Fintype I] [Fintype Ω] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)] [NeZero N] in
theorem utility_advice (v : (i : I) → Ω → Profile S → T i → ℝ) (z₀ : (i : I) → S i → T i)
    (ω : Ω) (s : Profile S) (K : Profile (Key S N)) (i : I) :
    utility ver hne v i ω (advice z₀ s K) = v i ω s (z₀ i (s i)) := by
  simp [utility, held, taggedPayoff, advice, Function.update_eq_self]

omit [Fintype I] [Fintype Ω] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)] [NeZero N] in
theorem utility_deviate (v : (i : I) → Ω → Profile S → T i → ℝ) (z₀ : (i : I) → S i → T i)
    (ω : Ω) (s : Profile S) (K : Profile (Key S N)) (i : I) (b : Action S T N i) :
    utility ver hne v i ω (Function.update (advice z₀ s K) i b) =
      taggedPayoff (K i) (fun r z ↦ v i ω (Function.update s i r) z) b.1 := by
  have hr : reports (Function.update (advice z₀ s K) i b) = Function.update s i b.1.report := by
    funext j
    by_cases h : j = i
    · subst j; simp [reports]
    · simp [reports, Function.update_of_ne h, advice]
  simp [utility, held, Function.update_of_ne (hne i), advice, hr]

/-- The exact target distribution of reports and signals projected from the recommendations. -/
def reportedCoupling (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (z₀ : (i : I) → S i → T i) (τ : Ω → Profile T → Law (Profile (Action S T N)))
    (he : Comparison.sameOutcome P Q (sourceRule z₀) τ) : Coupling P Q where
  weight ω s t := Q.weight ω t * pushWeight (τ ω t).weight reports s
  nonneg ω s t := mul_nonneg (Q.nonneg ω t) ((push (τ ω t) reports).nonneg s)
  right ω t := by
    rw [← Finset.mul_sum]
    have h := (push (τ ω t) reports).sum_one
    change _ * mass _ = _
    rw [show mass (pushWeight (τ ω t).weight reports) = 1 from h,mul_one]
  left ω s := by
    classical
    have hf (a : Profile (Action S T N)) :
        (∑ t, if reports a = s then Q.weight ω t * τ ω t a else 0) =
        ∑ u, if reports a = s then P.weight ω u * sourceRule z₀ ω u a else 0 := by
      by_cases h : reports a = s
      · simpa only [h,↓reduceIte] using he ω a
      · simp only [h, ↓reduceIte,Finset.sum_const_zero]
    calc
      _ = ∑ a, ∑ t, if reports a = s then Q.weight ω t * τ ω t a else 0 := by
        simp only [pushWeight, Finset.mul_sum, mul_ite, mul_zero]
        exact Finset.sum_comm
      _ = ∑ u, P.weight ω u * Rows.expected (sourceRule (N := N) z₀ ω u) (fun a ↦ if reports a = s then 1 else 0) := by
        simp_rw [hf]
        rw [Finset.sum_comm]
        simp only [Rows.expected, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      _ = _ := by
        have hex (u : Profile S) :
            Rows.expected (sourceRule (N := N) z₀ ω u) (fun a ↦ if reports a = s then 1 else 0) =
              if u = s then 1 else 0 := by
          rw [sourceRule,expected_push]
          change (∑ K : Profile (Key S N), (uniform : Law (Profile (Key S N))) K *
            (if u = s then 1 else 0)) = _
          rw [← Finset.sum_mul, show (∑ K, (uniform : Law (Profile (Key S N))) K) = 1 from uniform.sum_one,one_mul]
        simp only [hex,mul_ite,mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Homogeneity moves the conditional verification inequality to arbitrary finite weights. -/
private theorem raw_verification {X R Z H : Type*} [Fintype X] [Fintype R] [DecidableEq R]
    (h : H) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (v : X → R → Z → ℝ)
    (hv : ∀ x r z, v x r z ≤ 1) (r : R) (z₀ : Z)
    (hb : ∀ z, (∑ x, w x * v x r z) ≤ ∑ x, w x * v x r z₀)
    (hf : mass w / N ≤ ∑ x, w x * v x r z₀) (d : R → Fin N → H → TaggedDecision R Z N) :
    (∑ K : R → Fin N, ∑ x, w x * taggedPayoff K (v x) (d r (K r) h)) ≤
      ∑ K : R → Fin N, ∑ x, w x * taggedPayoff K (v x) ⟨r,K r,z₀⟩ := by
  classical
  by_cases hy : mass w = 0
  · simp [zero_of_mass_zero hw hy]
  have hm : 0 < mass w := lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hw x) (Ne.symm hy)
  let p (x : X) := w x / mass w
  have hp (x : X) : 0 ≤ p x := div_nonneg (hw x) hm.le
  have hs : ∑ x, p x = 1 := by simp only [p,← Finset.sum_div]; exact div_self hy
  have eqp (f : X → ℝ) : (∑ x, p x * f x) = (∑ x, w x * f x) / mass w := by
    simp only [p,div_mul_eq_mul_div,← Finset.sum_div]
  have best (z : Z) : (∑ x, p x * v x r z) ≤ ∑ x, p x * v x r z₀ := by
    rw [eqp,eqp]; exact div_le_div_of_nonneg_right (hb z) hm.le
  have floor' : 1 / (N : ℝ) ≤ ∑ x, p x * v x r z₀ := by
    rw [eqp, le_div_iff₀ hm,div_mul_eq_mul_div,one_mul]; exact hf
  have hraw := source_obedience_uniform h p hp hs v hv r z₀ best floor' d
  have hc : 0 < (Fintype.card (R → Fin N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := (div_le_div_iff_of_pos_right hc).mp hraw
  simp_rw [eqp,← Finset.sum_div] at hsum
  exact (div_le_div_iff_of_pos_right hm).mp hsum

omit [NeZero N] in
private theorem split_table_sum (i : I) (f : Key S N i → Foreign S N i → ℝ) :
    (∑ K : Profile (Key S N), f (K i) (fun j ↦ K j.1)) = ∑ h, ∑ k, f k h := by
  classical
  let e := Equiv.piSplitAt i (Key S N)
  calc
    _ = ∑ b : Key S N i × Foreign S N i, f b.1 b.2 :=
      e.sum_comp (fun b ↦ f b.1 b.2)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem average_advice (z₀ : (i : I) → S i → T i) (w : Ω × Profile S → ℝ)
    (u : Ω × Profile S → Profile (Action S T N) → ℝ) :
    (∑ x, w x * Rows.expected (sourceRule (N := N) z₀ x.1 x.2) (u x)) =
       (∑ K : Profile (Key S N), ∑ x, w x * u x (advice z₀ x.2 K)) /
         Fintype.card (Profile (Key S N)) := by
  classical
  simp only [sourceRule,expected_push,expected_uniform,Function.comp_apply, ← mul_div_assoc,
    Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Signal-row mass applies the same weight to the genuine and every claimed report. -/
def rowWeight (P : Information Ω (Profile S)) (i : I) (r : S i) (x : Ω × Profile S) : ℝ :=
  @ite ℝ (x.2 i = r) (Classical.propDecidable _) (P.weight x.1 x.2) 0

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)] in
private theorem weighted_true (P : Information Ω (Profile S)) (i : I) (r : S i)
    (v : Ω → Profile S → T i → ℝ) (z : T i) :
    (∑ x, rowWeight P i r x * v x.1 (Function.update x.2 i r) z) =
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v y.1 y.2.1 y.2.2) r z := by
  classical
  unfold Duality.sourceRowValue
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ω _
  apply Finset.sum_congr rfl; intro s _
  by_cases h : s i = r
  · subst r
    simp only [Function.update_eq_self,rowWeight,↓reduceIte]
  · simp [rowWeight,h]

/-- Obedience of the complete joint recommendation distribution, including all foreign keys. -/
theorem source_obedient (P : Information Ω (Profile S))
    (v : (i : I) → Ω → Profile S → T i → ℝ) (hv : ∀ i ω s z, v i ω s z ∈ Set.Icc (0:ℝ) 1)
    (z₀ : (i : I) → S i → T i)
    (hb : ∀ i r z, Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r z ≤
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r (z₀ i r))
    (hf : ∀ i r, mass (rowWeight P i r) / N ≤
      Duality.sourceRowValue P (fun s ↦ s i) (fun y ↦ v i y.1 y.2.1 y.2.2) r (z₀ i r)) :
    (game (N := N) ver hne v hv).Obedient (fun i s ↦ s i) P (sourceRule z₀) := by
  classical
  intro i r e
  let w := rowWeight P i r
  let V (x : Ω × Profile S) (r' : S i) (z : T i) := v i x.1 (Function.update x.2 i r') z
  let d (r' : S i) (c : Fin N) (h : Foreign S N i) := (e (⟨r',c,z₀ i r'⟩,h)).1
  have hw (x) : 0 ≤ w x := by dsimp [w,rowWeight]; split <;> first | apply P.nonneg | rfl
  have hb' (z) : (∑ x, w x * V x r z) ≤ ∑ x, w x * V x r (z₀ i r) := by
    simpa only [w,V,weighted_true] using hb i r z
  have hf' : mass w / N ≤ ∑ x, w x * V x r (z₀ i r) := by
    simpa only [w,V,weighted_true] using hf i r
  let F (k : Key S N i) (h : Foreign S N i) :=
    ∑ x, w x * taggedPayoff k (V x) (d r (k r) h)
  let B (k : Key S N i) (_ : Foreign S N i) :=
    ∑ x, w x * taggedPayoff k (V x) ⟨r,k r,z₀ i r⟩
  have hsum (h : Foreign S N i) : (∑ k, F k h) ≤ ∑ k, B k h :=
    raw_verification h w hw V (fun x r' z ↦ (hv i x.1 _ z).2) r (z₀ i r) hb' hf' d
  change (∑ x, w x * Rows.expected (sourceRule (N := N) z₀ x.1 x.2)
      (fun a ↦ utility ver hne v i x.1 (Function.update a i (e (a i))))) ≤
    ∑ x, w x * Rows.expected (sourceRule (N := N) z₀ x.1 x.2) (utility ver hne v i x.1)
  rw [average_advice,average_advice]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hx (K : Profile (Key S N)) :
      (∑ x, w x * utility ver hne v i x.1 (Function.update (advice z₀ x.2 K) i
        (e (advice z₀ x.2 K i)))) = F (K i) (fun j ↦ K j.1) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x.2 i = r
    · simp only [utility_deviate,V,d,advice,h]
    · simp [w,rowWeight,h]
  have hy (K : Profile (Key S N)) :
      (∑ x, w x * utility ver hne v i x.1 (advice z₀ x.2 K)) = B (K i) (fun j ↦ K j.1) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x.2 i = r
    · simp only [V,taggedPayoff, ↓reduceIte,utility_advice,← h,Function.update_eq_self]
    · simp [w,rowWeight,h]
  simp_rw [hx,hy]
  rw [split_table_sum,split_table_sum]
  exact Finset.sum_le_sum fun h _ ↦ hsum h

/-- An exact target never draws an action outside the support of the old authenticated
recommendations, even when either state--signal law has null rows. -/
private theorem target_support (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (z₀ : (i : I) → S i → T i) (τ : Ω → Profile T → Law (Profile (Action S T N)))
    (he : Comparison.sameOutcome P Q (sourceRule z₀) τ)
    (ω : Ω) (t : Profile T) (a : Profile (Action S T N)) (hw : Q.weight ω t * τ ω t a ≠ 0) :
    ∃ s K, advice z₀ s K = a := by
  classical
  by_contra! h
  have hi (s : Profile S) : sourceRule (N := N) z₀ ω s a = 0 := by
    change pushWeight uniform.weight (advice z₀ s) a = 0
    simp [pushWeight,h s]
  have hz := he ω a
  simp only [hi,mul_zero,Finset.sum_const_zero] at hz
  exact hw ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    mul_nonneg (Q.nonneg ω t) ((τ ω t).nonneg a)).mp hz t (Finset.mem_univ t))

private theorem payoff_congr {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
    (P : Information X Y) (σ : X → Y → Law A) (u v : X → Y → A → ℝ)
    (h : ∀ x y a, P.weight x y * σ x y a ≠ 0 → u x y a = v x y a) :
    payoff P σ u = payoff P σ v := by
  simp only [payoff,Rows.expected,Finset.mul_sum,← mul_assoc]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro a _
  by_cases hz : P.weight x y * σ x y a = 0
  · simp only [hz,zero_mul]
  · rw [h x y a hz]

private theorem reported_integral (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (z₀ : (i : I) → S i → T i) (τ : Ω → Profile T → Law (Profile (Action S T N)))
    (he : Comparison.sameOutcome P Q (sourceRule z₀) τ) (v : Ω → Profile S → Profile T → ℝ) :
    (∑ ω, ∑ s, ∑ t, (reportedCoupling P Q z₀ τ he).weight ω s t * v ω s t) =
      payoff Q τ (fun ω t a ↦ v ω (reports a) t) := by
  classical
  apply Finset.sum_congr rfl; intro ω _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  change (∑ s, Q.weight ω t * pushWeight (τ ω t).weight reports s * v ω s t) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [sum_push]
  rfl

/-- Switch only the decision to the observed private target signal. -/
def switch {i : I} (t : T i) (a : Action S T N i) : Action S T N i :=
  (switchDecision t a.1,a.2)

/-- For every normalized exact reproducer the private switch realizes the statistical
test on the single coupling obtained by projecting its reports. -/
theorem realizes_gain (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (v : (i : I) → Ω → Profile S → T i → ℝ) (hv : ∀ i ω s z, v i ω s z ∈ Set.Icc (0:ℝ) 1)
    (z₀ : (i : I) → S i → T i) (τ : Ω → Profile T → Law (Profile (Action S T N)))
    (he : Comparison.sameOutcome P Q (sourceRule z₀) τ) (i : I) :
    (game ver hne v hv).deviate (fun j t ↦ t j) Q τ i switch -
      (game ver hne v hv).follow Q τ i =
      Duality.decisionGain (reportedCoupling P Q z₀ τ he) (fun s ↦ s i) (fun t ↦ t i)
        (fun y ↦ v i y.1 y.2.1 y.2.2) (z₀ i) := by
  classical
  let C := reportedCoupling P Q z₀ τ he
  have hid : (game ver hne v hv).follow Q τ i =
      payoff Q τ (fun ω _ a ↦ v i ω (reports a) (z₀ i ((reports a) i))) := by
    apply payoff_congr; intro ω t a ha
    obtain ⟨s,K,rfl⟩ := target_support P Q z₀ τ he ω t a ha
    exact utility_advice ver hne v z₀ ω s K i
  have hdev : (game ver hne v hv).deviate (fun j t ↦ t j) Q τ i switch =
      payoff Q τ (fun ω t a ↦ v i ω (reports a) (t i)) := by
    apply payoff_congr; intro ω t a ha
    obtain ⟨s,K,rfl⟩ := target_support P Q z₀ τ he ω t a ha
    change utility ver hne v i ω (Function.update (advice z₀ s K) i
      (switch (t i) (advice z₀ s K i))) = _
    simp [utility_deviate,switch,switchDecision,advice,taggedPayoff,Function.update_eq_self]
  rw [hdev,hid,← reported_integral P Q z₀ τ he (fun ω s t ↦ v i ω s (t i)),
    ← reported_integral P Q z₀ τ he (fun ω s _ ↦ v i ω s (z₀ i (s i)))]
  simp only [Duality.decisionGain,← Finset.sum_mul,Coupling.left]

end QIS.Elicitation
