module

public import FCI.LatticeStep

/-!
# Scalar translations implemented on the entire Fock space
-/

@[expose] public section
noncomputable section
open Finset Module
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Sector.as_vacuum {v : State ι} (hv : Sector 0 v) : v = v ∅ • Fock.vacuum ι := by
  apply sub_eq_zero.mp
  apply (hv.sub ((vacuum_sector ι).smul _)).vacuum
  simp [Fock.vacuum]

theorem Implements.vacuum_phase {T : Op ι} {σ : Equiv.Perm ι} {u : ι → ℂ}
    (ht : Implements T σ u) : ∃ z : ℂ, ∀ v, Sector 0 v → T v = z • v := by
  have hv := mem_sector.mp (ht.conserves.sector 0 _ (mem_sector.mpr (vacuum_sector ι)))
  refine ⟨T (vacuum ι) ∅,fun v h => ?_⟩
  rw [h.as_vacuum,map_smul,smul_comm,hv.as_vacuum.symm]

end FCI.Fock

namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist}

theorem lattice_lift (t : Twist) (a : Site) :
    ∃ T : Op (Orb (Cell L H)), Implements T (shiftCell (cellOf L H a)) (latticePhase t a) ∧
    ∃ z : ℂ, ∀ (n : ℕ) (v : Space L H), ZeroMode t n v →
      T v = z • slideOp (cell_sends L H t a) n v := by
  obtain ⟨T,ht⟩ := monomial (shiftCell (cellOf L H a)) (latticePhase_norm t a)
  obtain ⟨z,hz⟩ := ht.vacuum_phase
  refine ⟨T,ht,z,?_⟩
  intro n v hv
  induction n generalizing v with
  | zero => rw [slideOp_zero _ hv,hz v hv.sector]
  | succ n ih =>
    have hs := mem_sector.mp (ht.conserves.sector _ _ (mem_sector.mpr hv.sector))
    apply sub_eq_zero.mp
    apply (hs.sub ((slideOp_ground _ _ _).sector.smul _)).separate
    intro i
    rw [map_sub,map_smul,ht.step,lattice_removal hv,ih _ (hv.ann _),smul_comm,sub_self]

theorem scalar_shift (hm : L*H = 3*N) (t : Twist) (a : Site) :
    ∃ T : Op (Orb (Cell L H)), ∃ u : Orb (Cell L H) → ℂ,
      Implements T (shiftCell (cellOf L H (3 • a))) u ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ ground L H t N, T v = z • v := by
  obtain ⟨T,ht,z,hz⟩ := lattice_lift (L := L) (H := H) t (3 • a)
  obtain ⟨w,hw⟩ := cell_scalar hm t a
  have h (v) (hv : v ∈ ground L H t N) : T v = (z*w) • v := by
    rw [hz N v hv,mul_smul]
    exact congrArg (z • ·) ((slideOp_at _ ⟨v,hv⟩).trans (congrArg Subtype.val (hw ⟨v,hv⟩)))
  refine ⟨T,_,ht,z*w,?_,h⟩
  have : Nontrivial (ground L H t N) := finrank_pos_iff.mp (by rw [ground_three hm]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : ground L H t N)
  have he := ht.norm v.val
  rw [h _ v.property,norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (fun e => hv (Subtype.ext e)))
    (he.trans (one_mul _).symm)

end FCI.Box
