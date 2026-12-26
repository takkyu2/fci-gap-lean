module

public import FCI.Bose.Loss.Degree

/-!
# Finitely supported canonical operators homogeneous in total charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}

inductive Body (S : Finset ι) : ℤ → Act ι K → Prop
  | zero (d) : Body S d 0
  | one : Body S 0 LinearMap.id
  | atom {i l f d} (hi : i ∈ S) (hf : Grade d l f) : Body S d (shift i l f)
  | smul {d A} (c : ℂ) (h : Body S d A) : Body S d (c • A)
  | add {d A B} (h : Body S d A) (k : Body S d B) : Body S d (A+B)
  | comp {d e A B} (h : Body S d A) (k : Body S e B) : Body S (d+e) (A.comp B)

variable {S T : Finset ι} {d e : ℤ} {A B : Act ι K}
namespace Body
variable {S T : Finset ι} {d e : ℤ} {A B : Act ι K}

theorem mono (h : Body S d A) (he : S ⊆ T) : Body T d A := by
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | atom hi hf => exact .atom (he hi) hf
  | smul c _ ih => exact .smul c ih
  | add _ _ ih ig => exact .add ih ig
  | comp _ _ ih ig => exact .comp ih ig

theorem adj (h : Body S d A) : Body S (-d) (LinearMap.adjoint A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | one => rw [LinearMap.adjoint_id,neg_zero]; exact .one
  | atom hi hf => rw [shift_adj]; exact .atom hi hf.flip
  | smul c _ ih => rw [map_smulₛₗ]; exact .smul _ ih
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | comp _ _ ih ig => rw [LinearMap.adjoint_comp,neg_add_rev]; exact .comp ig ih

theorem sum {J : Type*} {f : J → Act ι K} {s : Finset J}
    (h : ∀ i ∈ s, Body S d (f i)) : Body S d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem charge_rule (h : Body S d A) (v : Ket ι K) :
    A (particles ι K v) = particles ι K (A v) + (d:ℂ) • A v := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | atom hi hf => exact hf.particles _ _
  | smul c _ ih =>
    simp only [LinearMap.smul_apply,ih,map_smul,smul_add,smul_comm c (↑_:ℂ)]
  | add _ _ ih ig =>
    simp only [LinearMap.add_apply,ih,ig,map_add,smul_add]
    abel
  | comp _ _ ih ig =>
    simp only [LinearMap.comp_apply,ig,map_add,map_smul,ih,Int.cast_add,add_smul,add_assoc]


theorem slide (h : Body S d A)
    (ha : ∀ i ∈ S, ∀ l : Digit K, ∀ f : Digit K → ℂ, ∀ v, shift i l f (B v) = B (shift i l f v))
    (v : Ket ι K) : A (B v) = B (A v) := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | atom hi hf => exact ha _ hi _ _ _
  | smul c _ ih => simp only [LinearMap.smul_apply,ih,map_smul]
  | add _ _ ih ig => simp only [LinearMap.add_apply,ih,ig,map_add]
  | comp _ _ ih ig => simp only [LinearMap.comp_apply,ig,ih]

theorem disjoint (h : Body S d A) (k : Body T e B) (hst : Disjoint S T)
    (v : Ket ι K) : A (B v) = B (A v) := by
  apply h.slide
  intro i hi l f w
  symm
  exact k.slide (fun j hj n g v => commute_shift
    (ne_of_mem_of_not_mem hj (disjoint_left.mp hst hi)) n l g f v) w

end Body

end FCI.Bose.Loss
