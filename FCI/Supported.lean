module

public import FCI.GradedComm
public import FCI.Evolution

/-!
# Charge-graded local observables as closed subspaces
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Supported (S : Finset ι) (d : ℤ) (A : BOp ι) : Prop := Body S d A.toLinearMap

namespace Supported
variable {S T : Finset ι} {d e : ℤ} {A B : BOp ι}

theorem mono (h : Supported S d A) (he : S ⊆ T) : Supported T d A := Body.mono h he
theorem zero (S : Finset ι) (d : ℤ) : Supported S d 0 := Body.zero d
theorem one (S : Finset ι) : Supported S 0 1 := Body.one
theorem mul (h : Supported S d A) (k : Supported S e B) :
    Supported S (d+e) (A*B) := Body.comp h k
theorem adj (h : Supported S d A) : Supported S (-d) (star A) := by
  rw [Supported,ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.adjoint_toLinearMap]
  exact Body.adj h
theorem smul (h : Supported S d A) (c : ℂ) : Supported S d (c • A) := Body.smul c h
theorem add (h : Supported S d A) (k : Supported S d B) : Supported S d (A+B) := Body.add h k
theorem sub (h : Supported S d A) (k : Supported S d B) : Supported S d (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))
theorem sum {J : Type*} {f : J → BOp ι} {s : Finset J}
    (h : ∀ i ∈ s, Supported S d (f i)) : Supported S d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem graded (h : Supported S d A) (k : Supported T e B) (hst : Disjoint S T) :
    A*B = (-1:ℂ)^(d*e) • (B*A) := by
  apply ContinuousLinearMap.ext
  exact Body.graded h k hst

theorem commute (h : Supported S 0 A) (k : Supported T e B) (hst : Disjoint S T) :
    Commute A B := by
  simpa only [zero_mul,zpow_zero,one_smul] using! h.graded k hst

theorem conserves (h : Supported S 0 A) : Conserves A.toLinearMap := by
  intro v
  simpa using (Body.charge_rule h v).symm

def space (S : Finset ι) (d : ℤ) : Submodule ℂ (BOp ι) where
  carrier := {A | Supported S d A}
  zero_mem' := zero _ _
  add_mem' := fun h k => h.add k
  smul_mem' := fun c _ h => h.smul c

theorem closed (S : Finset ι) (d : ℤ) : IsClosed {A : BOp ι | Supported S d A} :=
  (space S d).isClosed_of_finiteDimensional

end Supported
end FCI.Fock
