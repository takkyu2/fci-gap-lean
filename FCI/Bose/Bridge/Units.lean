module

public import FCI.Bose.Relax.Absorb

/-!
# Matrix units on a finite-capacity site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}

def unitAt (i : ι) (a b : Digit K) :=
  shift i (b-a) (fun n => if n = a then 1 else 0)

theorem unit_val (i : ι) (a b : Digit K) (v : Ket ι K) (s : Config ι K) :
    unitAt i a b v s = if s i = a then v (s+stepAt i (b-a)) else 0 := by
  rw [unitAt,shift_at,ite_mul,one_mul,zero_mul]

theorem unit_body (hi : i ∈ S) (a b : Digit K) :
    Loss.Body S ((b.val:ℤ)-a.val) (unitAt i a b) := by
  apply Loss.Body.atom hi
  intro n hn
  have he : n = a := by by_contra h; simp [h] at hn
  subst n
  rw [add_sub_cancel]
  omega

theorem unit_adj (i : ι) (a b : Digit K) :
    LinearMap.adjoint (unitAt i a b) = unitAt i b a := by
  rw [unitAt,shift_adj,neg_sub,unitAt]
  congr 1
  funext n
  have he : n-(b-a) = a ↔ n = b := by rw [sub_eq_iff_eq_add,add_sub_cancel]
  simp [flipWeight,he]

theorem unit_product (i : ι) (a b c : Digit K) :
    (unitAt i a b).comp (unitAt i b c) = unitAt i a c := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  by_cases h : s i = a
  · have he : stepAt i (b-a) + stepAt i (c-b) = stepAt i (c-a) := by
      rw [stepAt,stepAt,← Pi.single_add,show b-a+(c-b)=c-a by abel]; rfl
    simp only [LinearMap.comp_apply,unit_val,h,ite_true,step_eq,add_sub_cancel,add_assoc,he]
  simp [unit_val,h]

theorem unit_diag (i : ι) (a : Digit K) (v : Ket ι K) (s : Config ι K) :
    unitAt i a a v s = if s i = a then v s else 0 := by simp [unit_val,stepAt]

theorem unit_sum (K : ℕ) (i : ι) : ∑ a : Digit K, unitAt i a a = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  rw [LinearMap.sum_apply]
  change EuclideanSpace.proj s _ = v s
  rw [map_sum]
  change (∑ a : Digit K, unitAt i a a v s) = v s
  simp [unit_diag]

end FCI.Bose.Bridge
