module

public import FCI.Bose.Spin.Supported
public import FCI.MatrixUnit
public import FCI.Creation

/-!
# An operator commuting with every spin is a scalar
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}

theorem vacuum_projector : Spin.Body (univ : Finset ι) 0 (matrixUnit ∅ ∅) := by
  have aux (S : Finset ι) : ∃ X : Op ι, Spin.Body univ 0 X ∧
      ∀ v u, X v u = if Disjoint S u then v u else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨LinearMap.id,.one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨X,hX,he⟩ := ih
      have hb : Spin.Body (univ : Finset ι) 0 (LinearMap.id + (-1:ℂ) • occ i) :=
        .add .one (.smul _ (.occupation (mem_univ i)))
      refine ⟨_,hb.comp hX,fun v u => ?_⟩
      by_cases hu : i ∈ u <;>
        simp [occ_at,disjoint_insert_left,hu,he]
  obtain ⟨X,hX,he⟩ := aux univ
  have hh : X = matrixUnit ∅ ∅ := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro u
    rw [he,unit_at]
    by_cases hu : u = ∅ <;> simp [hu]
    intro hd
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hu
    exact (disjoint_left.mp hd (mem_univ i) hi).elim
  rwa [← hh]


def Away (S : Finset ι) (A : Op ι) : Prop :=
  ∀ i ∉ S, (∀ v, lower i (A v) = A (lower i v)) ∧ (∀ v, raise i (A v) = A (raise i v))

def Grade (d : ℤ) (A : Op ι) : Prop :=
  ∀ v, A (charge ι v) = charge ι (A v) + (d:ℂ) • A v

theorem Away.scalar_at (h : Away ∅ A) (v : State ι) (s : Finset ι) :
    A v s = A (vacuum ι) ∅ * v s := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have he : matrixUnit ∅ ∅ v = v ∅ • vacuum ι := by
      ext u
      by_cases hu : u = ∅ <;> simp [unit_at,vacuum,hu]
    have hc := vacuum_projector.slide (B:=A) (fun i _ => (h i (notMem_empty _)).1)
      (fun i _ => (h i (notMem_empty _)).2) v
    rw [he,map_smul] at hc
    simpa [unit_at,mul_comm] using congrArg (fun x : State ι => x ∅) hc
  | @insert i s hi ih =>
    simpa only [← (h i (notMem_empty _)).1,lower_at,ite_eq_right hi] using ih (lower i v)

theorem Away.empty (h : Away ∅ A) (hg : Grade d A) : Spin.Body ∅ d A := by
  have he : A = A (vacuum ι) ∅ • (LinearMap.id : Op ι) :=
    LinearMap.ext fun v => PiLp.ext fun s => h.scalar_at v s
  by_cases hd : d = 0
  · subst d
    rw [he]
    exact .smul _ .one
  have hz : A = 0 := by
    apply LinearMap.ext
    intro v
    have ht := hg v
    rw [he,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.id_apply,
      map_smul] at ht
    have hh := (smul_eq_zero.mp (left_eq_add.mp ht)).resolve_left (by exact_mod_cast hd)
    rw [he]
    exact hh
  rw [hz]
  exact .zero _

end FCI.Bose.Bridge
