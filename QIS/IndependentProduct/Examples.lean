module

public import QIS.IndependentProduct.Revelation

/-! The exact operational costs in the same-player and distinct-player fair-bit products. -/
@[expose] public noncomputable section
open scoped BigOperators
open Finset
namespace QIS.IndependentProduct

private theorem information_ext {W A : Type} [Fintype W] [Fintype A] {P Q : Information W A}
    (h : infoLaw P = infoLaw Q) : P = Q := by
  have hw : P.weight = Q.weight := by
    funext w a; exact congrArg (fun u : Law (W × A) ↦ u (w,a)) h
  cases P; cases Q; congr

private instance uniquePair (A B : Type) [Unique A] [Unique B] : Unique (A × B) where
  default := (default,default)
  uniq _ := Subsingleton.elim ..

section DeterministicProducts
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  (p : Law W) (q : Law V)

private theorem avg_blank [∀ i, Unique (A i)] (v : W × ((i : I) → A i) → ℝ) :
    avg (infoLaw (blank A p)) v = avg p (fun w ↦ v (w,default)) := by
  simp only [avg, infoLaw, blank, Fintype.sum_prod_type, Fintype.sum_unique]

private theorem avg_deterministic (d : W → (i : I) → A i) (v : W × ((i : I) → A i) → ℝ) :
    avg (infoLaw (deterministic p d)) v = avg p (fun w ↦ v (w,d w)) := by
  classical
  simp [avg, infoLaw, deterministic, Fintype.sum_prod_type, ite_mul]

theorem blank_product [∀ i, Unique (A i)] [∀ i, Unique (B i)] [∀ i, Unique (A i × B i)] :
    productInfo (blank A p) (blank B q) = blank (fun i ↦ A i × B i) (pair p q) := by
  apply information_ext; apply law_ext; intro v
  have hd (x : W) (y : V) : pack (profiles A B) (x,default) (y,default) = ((x,y),default) :=
    Prod.ext rfl (Subsingleton.elim ..)
  simp only [productInfo, avg_information, avg_blank, avg_pair, hd]
  congr 1; funext w; congr 1; funext y
  exact congrArg (fun z ↦ v ((w,y),z)) (Subsingleton.elim ..)

theorem deterministic_product (d : W → (i : I) → A i) (k : V → (i : I) → B i) :
    productInfo (deterministic p d) (deterministic q k) =
      deterministic (pair p q) (fun x i ↦ (d x.1 i,k x.2 i)) := by
  apply information_ext; apply law_ext; intro v
  simp only [productInfo, avg_information, avg_deterministic, avg_pair]
  rfl

end DeterministicProducts

namespace FairBits

/-- Two players, one of whom observes the state; the other sees the constant false. -/
def signal (active w i : Bool) := if i = active then w else false
abbrev oldBits := blank (fun _ : Bool ↦ Unit) (uniform (X := Bool))
abbrev newBits (active : Bool) := deterministic (uniform (X := Bool)) (signal active)

theorem factor_value (active : Bool) : value oldBits (newBits active) = 1/2 := by
  let m := fun _ : Bool ↦ false
  have h := deterministic_value (fun _ : Bool ↦ Unit) (uniform (X := Bool)) (signal active) m active
  have peak (i z : Bool) : signalLaw (uniform (X := Bool)) (signal active) i z =
      if i = active then (1/2 : ℝ) else if z then 0 else 1 := by
    cases active <;> cases i <;> cases z <;> norm_num [signalLaw, push, pushWeight, uniform, signal]
  rw [h]
  · norm_num [peak]
  · intro i z; cases z <;> simp [m, peak]; split <;> norm_num
  · intro i; simp [m, peak]; split <;> norm_num

private def peak (active z₁ z₂ : Bool) : ℝ :=
  if active then 1/4 else if z₁ || z₂ then 0 else 1

/-- Both factors reveal to player false. This attains the upper bound strictly above the lower. -/
theorem same_player :
    value (productInfo oldBits oldBits) (productInfo (newBits false) (newBits false)) = 3/4 := by
  let _ : (_ : Bool) → Unique (Unit × Unit) := fun _ ↦ uniquePair Unit Unit
  rw [blank_product, deterministic_product]
  let d := fun (xy : Bool × Bool) i ↦ (signal false xy.1 i,signal false xy.2 i)
  let p := pair (uniform (X := Bool)) (uniform (X := Bool))
  let m := fun _ : Bool ↦ (false,false)
  have freq (i : Bool) (z : Bool × Bool) : signalLaw p d i z = peak (!i) z.1 z.2 := by
    rcases z with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;>
      norm_num [d,p,peak,signalLaw,push,pushWeight,pair,uniform,signal,Fintype.sum_prod_type]
  change value _ (deterministic p d) = _
  rw [deterministic_value _ p d m false]
  · norm_num [freq,peak,m]
  · intro i z; rcases z with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;> norm_num [freq,peak,m]
  · intro i; cases i <;> norm_num [freq,peak,m]

/-- Different players see the two states. This attains the lower bound strictly below the upper. -/
theorem different_players :
    value (productInfo oldBits oldBits) (productInfo (newBits false) (newBits true)) = 1/2 := by
  let _ : (_ : Bool) → Unique (Unit × Unit) := fun _ ↦ uniquePair Unit Unit
  rw [blank_product, deterministic_product]
  let d := fun (xy : Bool × Bool) i ↦ (signal false xy.1 i,signal true xy.2 i)
  let p := pair (uniform (X := Bool)) (uniform (X := Bool))
  let m := fun _ : Bool ↦ (false,false)
  have freq (i : Bool) (z : Bool × Bool) : signalLaw p d i z =
      if (if i then z.1 else z.2) then (0:ℝ) else 1/2 := by
    rcases z with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;>
      norm_num [d,p,signalLaw,push,pushWeight,pair,uniform,signal,Fintype.sum_prod_type]
  change value _ (deterministic p d) = _
  rw [deterministic_value _ p d m false]
  · norm_num [freq,m]
  · intro i z; rcases z with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;> norm_num [freq,m]
  · intro i; cases i <;> norm_num [freq,m]

end FairBits
end QIS.IndependentProduct
