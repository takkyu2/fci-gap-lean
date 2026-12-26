module

public import FCI.NumberWord

/-!
# The charged pieces of the local physical CAR algebra

The integer grade counts particles removed. We keep the ambient two-orbital
space throughout, including for a small region of a large torus.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

inductive Body (S : Finset ι) : ℤ → Op ι → Prop
  | zero (d) : Body S d 0
  | one : Body S 0 LinearMap.id
  | lower {i} (hi : i ∈ S) : Body S 1 (ann i)
  | raise {i} (hi : i ∈ S) : Body S (-1) (create i)
  | smul {d A} (c : ℂ) (h : Body S d A) : Body S d (c • A)
  | add {d A B} (h : Body S d A) (k : Body S d B) : Body S d (A+B)
  | comp {d e A B} (h : Body S d A) (k : Body S e B) : Body S (d+e) (A.comp B)

namespace Body
variable {S T : Finset ι} {d e : ℤ} {A B : Op ι}

theorem mono (h : Body S d A) (he : S ⊆ T) : Body T d A := by
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | lower hi => exact .lower (he hi)
  | raise hi => exact .raise (he hi)
  | smul c _ ih => exact .smul c ih
  | add _ _ ih ig => exact .add ih ig
  | comp _ _ ih ig => exact .comp ih ig

theorem adj (h : Body S d A) : Body S (-d) (LinearMap.adjoint A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | one => rw [LinearMap.adjoint_id,neg_zero]; exact .one
  | lower hi => rw [ann_adj]; exact .raise hi
  | raise hi => rw [create_adj,neg_neg]; exact .lower hi
  | smul c _ ih => rw [map_smulₛₗ]; exact .smul _ ih
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | comp _ _ ih ig => rw [LinearMap.adjoint_comp,neg_add_rev]; exact .comp ig ih

theorem sum {J : Type*} {f : J → Op ι} {s : Finset J}
    (h : ∀ i ∈ s, Body S d (f i)) : Body S d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem occupation {i : ι} (hi : i ∈ S) : Body S 0 (occ i) := by
  simpa only [neg_add_cancel,occ] using (Body.raise hi).comp (Body.lower hi)

theorem charge_rule (h : Body S d A) (v : State ι) :
    A (charge ι v) = charge ι (A v) + (d:ℂ) • A v := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | @lower i hi => simpa using lower_ann i v
  | @raise i hi =>
    have he : (ann i).comp (charge ι) = (charge ι).comp (ann i) + ann i :=
      LinearMap.ext (lower_ann i)
    have hc : LinearMap.adjoint (charge ι) = charge ι := by rw [charge,dΓ_adj,Matrix.conjTranspose_one]
    have hh := congrArg LinearMap.adjoint he
    rw [LinearMap.adjoint_comp,map_add,LinearMap.adjoint_comp,hc,ann_adj] at hh
    have ha := LinearMap.congr_fun hh v
    simp only [LinearMap.comp_apply,LinearMap.add_apply] at ha
    rw [ha]
    simp
  | smul c _ ih =>
    simp only [LinearMap.smul_apply,ih,map_smul,smul_add,smul_comm c (↑_:ℂ)]
  | add _ _ ih ig =>
    simp only [LinearMap.add_apply,ih,ig,map_add,smul_add]
    abel
  | comp _ _ ih ig =>
    simp only [LinearMap.comp_apply,ig,map_add,map_smul,ih,Int.cast_add,add_smul,add_assoc]

end Body
end FCI.Fock
