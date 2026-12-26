module

public import FCI.Supported
public import FCI.Bose.Number

/-!
# Spin observables of specified charge supported on finitely many hard-core sites
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin

open Fock Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

inductive Body (S : Finset ι) : ℤ → Op ι → Prop
  | zero (d) : Body S d 0
  | one : Body S 0 LinearMap.id
  | lower {i} (hi : i ∈ S) : Body S 1 (Bose.lower i)
  | raise {i} (hi : i ∈ S) : Body S (-1) (Bose.raise i)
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
  | lower hi => rw [lower_adj]; exact .raise hi
  | raise hi => rw [raise_adj,neg_neg]; exact .lower hi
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
  have he : occ i = (Bose.raise i).comp (Bose.lower i) :=
    LinearMap.ext fun v => (raise_lower i v).symm
  rw [he]
  simpa only [neg_add_cancel] using (Body.raise hi).comp (Body.lower hi)

theorem charge_rule (h : Body S d A) (v : State ι) :
    A (charge ι v) = charge ι (A v) + (d:ℂ) • A v := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | @lower i hi => simpa using lower_charge i v
  | @raise i hi =>
    have he : (Bose.lower i).comp (charge ι) = (charge ι).comp (Bose.lower i) + Bose.lower i :=
      LinearMap.ext (lower_charge i)
    have hc : LinearMap.adjoint (charge ι) = charge ι := by rw [charge,dΓ_adj,Matrix.conjTranspose_one]
    have hh := congrArg LinearMap.adjoint he
    rw [LinearMap.adjoint_comp,map_add,LinearMap.adjoint_comp,hc,lower_adj] at hh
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

variable {S T : Finset ι} {d e : ℤ} {A B : Op ι}

theorem raise_comm (i j : ι) (v : State ι) :
    Bose.raise i (Bose.raise j v) = Bose.raise j (Bose.raise i v) := by
  have h : (Bose.lower j).comp (Bose.lower i) = (Bose.lower i).comp (Bose.lower j) :=
    LinearMap.ext (lower_lower j i)
  have he := congrArg LinearMap.adjoint h
  rw [LinearMap.adjoint_comp,LinearMap.adjoint_comp,lower_adj,lower_adj] at he
  exact LinearMap.congr_fun he v

theorem Body.slide (h : Body S d A)
    (ha : ∀ i ∈ S, ∀ v, Bose.lower i (B v) = B (Bose.lower i v))
    (hc : ∀ i ∈ S, ∀ v, Bose.raise i (B v) = B (Bose.raise i v))
    (v : State ι) : A (B v) = B (A v) := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | lower hi => exact ha _ hi _
  | raise hi => exact hc _ hi _
  | smul c _ ih => simp only [LinearMap.smul_apply,ih,map_smul]
  | add _ _ ih ig => simp only [LinearMap.add_apply,ih,ig,map_add]
  | comp _ _ ih ig => simp only [LinearMap.comp_apply,ig,ih]

theorem Body.disjoint (h : Body S d A) (k : Body T e B) (hst : Disjoint S T)
    (v : State ι) : A (B v) = B (A v) := by
  apply h.slide
  · intro i hi w
    symm
    exact k.slide (fun j _ => lower_lower j i)
      (fun j hj v => (lower_raise_ne (ne_of_mem_of_not_mem hi (disjoint_right.mp hst hj)) v).symm) w
  intro i hi w
  symm
  exact k.slide (fun j hj => lower_raise_ne (ne_of_mem_of_not_mem hj (disjoint_left.mp hst hi)))
    (fun j _ => raise_comm j i) w


end FCI.Bose.Spin
