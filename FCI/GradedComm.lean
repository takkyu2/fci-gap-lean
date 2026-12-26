module

public import FCI.LocalCAR

/-!
# Graded locality on the full Fock space
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S T : Finset ι} {d e : ℤ} {A B : Op ι}

theorem ann_create_far {i j : ι} (h : i ≠ j) (v : State ι) :
    ann i (create j v) = -create j (ann i v) :=
  eq_neg_of_add_eq_zero_left ((ann_create i j v).trans (ite_eq_right h))

theorem raise_raise (i j : ι) (v : State ι) :
    create i (create j v) = -create j (create i v) := by
  have h : (ann j).comp (ann i) = -((ann i).comp (ann j)) := LinearMap.ext (ann_ann j i)
  have h' := congrArg LinearMap.adjoint h
  rw [LinearMap.adjoint_comp,map_neg,LinearMap.adjoint_comp,ann_adj,ann_adj] at h'
  exact LinearMap.congr_fun h' v

theorem Body.slide (h : Body S d A)
    (ha : ∀ i ∈ S, ∀ v, ann i (B v) = (-1:ℂ)^e • B (ann i v))
    (hc : ∀ i ∈ S, ∀ v, create i (B v) = (-1:ℂ)^(-e) • B (create i v))
    (v : State ι) : A (B v) = (-1:ℂ)^(d*e) • B (A v) := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | lower hi => rw [one_mul]; exact ha _ hi _
  | raise hi => rw [neg_one_mul]; exact hc _ hi _
  | smul c _ ih =>
    simp only [LinearMap.smul_apply,ih,map_smul]
    exact smul_comm _ _ _
  | add _ _ ih ig =>
    simp only [LinearMap.add_apply,ih,ig,map_add,smul_add]
  | comp _ _ ih ig =>
    simp only [LinearMap.comp_apply,ig,map_smul,ih,add_mul,zpow_add₀ (show (-1:ℂ) ≠ 0 by simp),
      mul_smul]
    exact smul_comm _ _ _

theorem Body.sign (h : Body S d A) {j : ι} (hj : j ∉ S)
    (v : State ι) : A (ann j v) = (-1:ℂ)^d • ann j (A v) := by
  have hh (i) (hi : i ∈ S) := ne_of_mem_of_not_mem hi hj
  simpa only [mul_one] using h.slide (B := ann j) (e := 1)
    (fun i _ w => by simp [ann_ann i j w])
    (fun i hi w => by rw [ann_create_far (hh i hi).symm]; simp) v

theorem Body.sign_raise (h : Body S d A) {j : ι} (hj : j ∉ S)
    (v : State ι) : A (create j v) = (-1:ℂ)^(-d) • create j (A v) := by
  simpa only [mul_neg_one] using h.slide (B := create j) (e := -1)
    (fun i hi w => by rw [ann_create_far (ne_of_mem_of_not_mem hi hj)]; simp)
    (fun i _ w => by rw [raise_raise i j w]; simp) v

theorem Body.graded (h : Body S d A) (k : Body T e B) (hst : Disjoint S T)
    (v : State ι) : A (B v) = (-1:ℂ)^(d*e) • B (A v) := by
  apply h.slide
  · intro i hi w
    rw [k.sign (disjoint_left.mp hst hi),smul_smul,← mul_zpow]
    simp
  · intro i hi w
    rw [k.sign_raise (disjoint_left.mp hst hi),smul_smul,← mul_zpow]
    simp

theorem Body.commute (h : Body S 0 A) (k : Body T e B) (hst : Disjoint S T) :
    Commute A B := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  simpa only [zero_mul,zpow_zero,one_smul] using h.graded k hst v

end FCI.Fock
