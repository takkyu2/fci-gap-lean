module

public import FCI.Bose.Bridge.Peel

/-!
# The local spin algebra is the charge-graded commutant of the exterior
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}

theorem assemble (i : ι) (A : Op ι) :
    A = (occ i*peel i A + occ i*peel i (A*lower i)*raise i) +
      (lower i*peel i (raise i*A) + lower i*peel i (raise i*A*lower i)*raise i) := by
  have hu (v : State ι) : occ i (raise i v) = raise i v := by
    ext s
    by_cases hi : i ∈ s <;> simp [occ_at,raise_at,hi]
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s
  · simp [occ_at,lower_at,peel_at,hi,hu,lower_raise,map_sub]
  simp [occ_at,lower_at,peel_at,hi,hu,lower_raise,raise_at,erase_insert hi,map_sub]

theorem Local.body (h : Local S d A) : Spin.Body S d A := by
  induction S using Finset.induction_on generalizing d A with
  | empty => exact h.off.empty h.grade
  | @insert i S hi ih =>
    have p := Spin.Body.occupation (mem_insert_self i S)
    have b := Spin.Body.lower (mem_insert_self i S)
    have r := Spin.Body.raise (mem_insert_self i S)
    have lift {e X} (k : Local (insert i S) e X) : Spin.Body (insert i S) e (Bridge.peel i X) :=
      (ih k.peel).mono (subset_insert ..)
    rw [assemble i A]
    apply Spin.Body.add <;> apply Spin.Body.add
    · simpa only [zero_add] using! p.comp (lift h)
    · simpa only [zero_add,show d+1+-1 = d by omega] using!
        (p.comp (lift (h.mul (local_of_body b)))).comp r
    · simpa only [show 1+(-1+d) = d by omega] using!
        b.comp (lift ((local_of_body r).mul h))
    simpa only [show 1+(-1+d+1)+-1 = d by omega] using!
      (b.comp (lift (((local_of_body r).mul h).mul (local_of_body b)))).comp r

theorem global_body (hg : Grade d A) : Spin.Body univ d A :=
  Local.body ⟨fun i hi => (hi (mem_univ i)).elim,hg⟩

theorem global_spin {X : BOp ι} (h : Conserves X.toLinearMap) : Spin.Supported univ 0 X :=
  global_body (fun v => by simpa using (h v).symm)

end FCI.Bose.Bridge
