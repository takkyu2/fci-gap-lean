module

public import FCI.CellScalar

/-!
# The one-particle rule for exact lattice shifts
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H n : ℕ} [NeZero L] [NeZero H] {t : Twist} {v : Space L H}

def latticePhase (t : Twist) (a : Site) (i : Orb (Cell L H)) :=
  translationFactor i.1 (Z a) * bridge t i.1 a 0

theorem latticePhase_norm (t : Twist) (a : Site) (i : Orb (Cell L H)) :
    ‖latticePhase t a i‖ = 1 := by
  rw [latticePhase,translationFactor,skew_lattice,Complex.exp_int_mul_two_pi_mul_I,one_mul,
    shiftAmp_eq,norm_mul,bridge_norm,mul_zero,Complex.exp_zero,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (env_pos _),envelopeAt,← exp_add]
  simp
  ring

theorem lattice_read (hv : Low t v) (a : Site) (x : Cell L H) (i : Fin 2) :
    mode (shiftedRow t (Z a) (x,i)) v =
    latticePhase t a (x,i) • ann (land x a,i) v := by
  rw [shifted_read]
  have h₀ := move_base t x a 0
  have h₁ := move_linear t x a 0
  rw [zero_add] at h₀ h₁
  have he : localJet t x (Z a) i.val v -
      (if i = 1 then conj (Z a) else 0) • localJet t x (Z a) 0 v =
      bridge t x a 0 • boost i • ann (land x a,i) v := by
    fin_cases i
    · simp only [Fin.zero_eta,zero_ne_one,ite_false,zero_smul,sub_zero]
      rw [h₀,local_base,LinearMap.smul_apply,LinearMap.smul_apply,hv.project]
    · simp only [Fin.mk_one,ite_true]
      rw [h₁,h₀,local_next,LinearMap.smul_apply,LinearMap.smul_apply,
        LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hv.project,
        smul_add,smul_comm (conj (Z a)),add_sub_cancel_right]
  rw [he,latticePhase,mul_smul]
  simp only [smul_comm _ (boost i),smul_inv_smul₀ (boost_ne i)]

theorem lattice_removal (hv : ZeroMode t (n+1) v) (a : Site) (i : Orb (Cell L H)) :
    ann i (slideOp (cell_sends L H t a) (n+1) v) =
      latticePhase t a i • slideOp (cell_sends L H t a) n
        (ann (shiftCell (cellOf L H a) i) v) := by
  obtain ⟨x,i⟩ := i
  rw [shifted_advance _ hv,lattice_read hv.low,map_smul]
  rfl

end FCI.Box
