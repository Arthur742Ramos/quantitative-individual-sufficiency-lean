module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Log

/-! A full cycle of verifiers and the least binary field large enough for all signal alphabets. -/

@[expose] public noncomputable section

namespace QIS.PolynomialParameters

open Finset

def cyclicVerifier (I : Type) [Fintype I] : Equiv.Perm I :=
  (Fintype.equivFin I).symm.permCongrHom (finRotate (Fintype.card I))

theorem cyclicVerifier_ne {I : Type} [Fintype I] [Nontrivial I] (i : I) :
    cyclicVerifier I i ≠ i := by
  classical
  let e := Fintype.equivFin I
  have hn : 2 ≤ Fintype.card I := Fintype.one_lt_card
  have hn' : finRotate (Fintype.card I) (e i) ≠ e i := Equiv.Perm.mem_support.mp (by
    rw [support_finRotate_of_le hn]; exact mem_univ _)
  intro h
  apply hn'
  change e.symm (finRotate (Fintype.card I) (e i)) = i at h
  simpa using congrArg e h

theorem cyclicVerifier_isCycle (I : Type) [Fintype I] [Nontrivial I] : (cyclicVerifier I).IsCycle := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := finRotate (Fintype.card I)
  have hn : 2 ≤ Fintype.card I := Fintype.one_lt_card
  obtain ⟨x,_,hr⟩ := isCycle_finRotate_of_le hn
  refine ⟨e x, cyclicVerifier_ne _, ?_⟩
  intro y _
  have hy : f (e.symm y) ≠ e.symm y := Equiv.Perm.mem_support.mp (by
    dsimp only [f]; rw [support_finRotate_of_le hn]; exact mem_univ _)
  obtain ⟨j,hj⟩ := hr hy
  refine ⟨j, ?_⟩
  change ((e.permCongrHom f) ^ j) (e x) = y
  rw [← map_zpow]
  change e ((f ^ j) (e.symm (e x))) = y
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using congrArg e hj

variable {I : Type} [Fintype I] (S T : I → Type) [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

def bound : ℕ := max 2 (max (univ.sup fun i ↦ Fintype.card (S i)) (univ.sup fun i ↦ Fintype.card (T i)))

def tagCount : ℕ := 2 ^ Nat.clog 2 (bound S T)

theorem bound_two : 2 ≤ bound S T := le_max_left _ _

theorem source_le_bound (i : I) : Fintype.card (S i) ≤ bound S T :=
  (le_sup (f := fun j ↦ Fintype.card (S j)) (mem_univ i)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem target_le_bound (i : I) : Fintype.card (T i) ≤ bound S T :=
  (le_sup (f := fun j ↦ Fintype.card (T j)) (mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- The chosen power covers the explicit bound, is the least covering power of two,
and is strictly smaller than twice that bound. -/
theorem tagCount_spec : bound S T ≤ tagCount S T ∧
    (∀ n : ℕ, bound S T ≤ 2 ^ n → tagCount S T ≤ 2 ^ n) ∧ tagCount S T < 2 * bound S T := by
  let m := bound S T
  have hm : 1 < m := bound_two S T
  have hpos := Nat.clog_pos (b := 2) (by decide) hm
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hm
  refine ⟨Nat.le_pow_clog (by decide) _, fun n hn ↦ Nat.pow_le_pow_right (by decide)
    (Nat.clog_le_of_le_pow hn), ?_⟩
  change 2 ^ Nat.clog 2 m < 2 * m
  calc
    _ = 2 ^ (Nat.clog 2 m).pred * 2 := by
      rw [← pow_succ]
      exact congrArg (fun n : ℕ ↦ 2 ^ n) (Nat.succ_pred_eq_of_pos hpos).symm
    _ < _ := by omega

abbrev BinaryField := GaloisField 2 (Nat.clog 2 (bound S T))

theorem card_binaryField : Nat.card (BinaryField S T) = tagCount S T :=
  GaloisField.card 2 _ (Nat.clog_pos (by decide) (bound_two S T)).ne'

end QIS.PolynomialParameters
