module

public import QIS.SingleAgent

/-! The fixed-prior, one-sided, single-agent experiment deficiency as an explicit variational
identity. The garbling is chosen before observing the state. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace QIS.SingleAgent

variable {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T]
  (P : Information Ω S) (Q : Information Ω T)

/-- Minimum TV between the new state/signal experiment and a garbling of the old one. -/
def deficiency := sInf (Set.range (fun g : S → Law T ↦ tv (projected P Q (fun s ↦ (g s).weight)) 0))

/-- Observing the complete experiment as the only player gives the exact fixed-prior
Le Cam value. The statement is invariant to bijective codings of the signals. -/
theorem operational_eq_deficiency (prior : P.prior = Q.prior) [Nonempty T] :
    Comparison.R P Q (fun (_ : Unit) ↦ @id S) (fun (_ : Unit) ↦ @id T) = deficiency P Q := by
  classical
  let o (_ : Unit) := @id S
  let n (_ : Unit) := @id T
  let ft : Law T := point (Classical.choice inferInstance)
  let seed := independentCoupling P Q prior ft
  have hf := Comparison.free_nonempty P Q o n (fun _ ↦ ft) seed
  have hR : Comparison.R P Q o n = Comparison.eta P Q o n :=
    le_antisymm (csInf_le_csInf ⟨0,fun _ he ↦ he.1⟩ hf (Comparison.free_to_operational P Q o n))
      (eta_le_R_of_equiv P Q (fun _ : Unit ↦ Equiv.refl S) (fun _ : Unit ↦ Equiv.refl T) prior)
  change Comparison.R P Q o n = _
  rw [hR]
  have hn : (Set.range (fun g : S → Law T ↦ tv (projected P Q (fun s ↦ (g s).weight)) 0)).Nonempty :=
    ⟨_,⟨fun _ ↦ ft,rfl⟩⟩
  apply le_antisymm
  · apply le_csInf hn
    rintro b ⟨g,rfl⟩
    obtain ⟨C,hc⟩ := experiment_repair P Q prior g
    apply csInf_le ⟨0,fun _ h ↦ h.1⟩
    refine ⟨tv_nonneg _ _,C,fun _ r ↦ reindexLaw (Equiv.refl T) (g r),?_⟩
    exact fun i ↦ (repaired_distance C (fun _ : Unit ↦ Equiv.refl S) (fun _ ↦ Equiv.refl T) g hc i).le
  · apply le_csInf hf
    rintro b ⟨_,C,g,hC⟩
    have hd : deficiency P Q ≤ tv (projected P Q (fun s ↦ (g () s).weight)) 0 :=
      csInf_le ⟨0,fun _ ⟨_,h⟩ ↦ h ▸ tv_nonneg _ _⟩ ⟨g (),rfl⟩
    refine hd.trans (le_trans ?_ (hC ()))
    rw [Duality.rows_distance_eq_residual C o n g ()]
    simp only [tv,Pi.zero_apply,sub_zero,Fintype.sum_prod_type]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum; intro ω _
    rw [Finset.sum_comm (s := (Finset.univ : Finset S))]
    apply Finset.sum_le_sum; intro t _
    have hr := C.right ω t
    rw [projected,← hr,← Finset.sum_sub_distrib]
    have ha := Finset.abs_sum_le_sum_abs (fun s ↦ C.weight ω s t - P.weight ω s * g () s t) Finset.univ
    simpa [Duality.informationResidual,o,n] using ha

end QIS.SingleAgent
