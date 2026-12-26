module

public import FCI.Bose.Net.Permutation

/-!
# Winding and phase of an exact twisted spin translation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}
open _root_.FCI.Frame
variable {p i : Orb (Cell L H)} {C : ℝ}

theorem displacer_norm (u z : ℂ) :
    ‖displacer u z‖ = exp (‖z‖^2/4-‖z+u‖^2/4) := by
  rw [displacer,Complex.norm_exp]
  congr 1
  simp only [Complex.div_ofNat_re,Complex.sub_re,Complex.ofReal_re,Complex.neg_re,
    Complex.neg_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,
    Complex.normSq_apply,Complex.add_re,Complex.add_im]
  ring

variable [NeZero L] [NeZero H]

def wrapIndex (a : Site) (i : Orb (Cell L H)) := wind L H (loc i.1+a)

theorem wraps (a : Site) (i : Orb (Cell L H)) :
    Bose.tile i + pos a = Bose.tile (shiftCell (cellOf L H a) i) +
      Z (turn (2*L) H (wrapIndex a i)) := by
  have he := resolve L H (loc i.1+a)
  rw [map_add,cellOf_loc] at he
  rw [Bose.tile,Bose.tile,shiftCell_at,← pos_turn,wrapIndex,add_assoc,
    add_assoc,← pos_add,← pos_add]
  dsimp
  rw [he]

def latticePhase (t : Twist) (a : Site) (i : Orb (Cell L H)) :=
  let j := shiftCell (cellOf L H a) i
  (scalar (loc i.1) i.2)⁻¹ * displacer (pos a) (Bose.tile i) *
    Bose.seam t L H (wrapIndex a i) (Bose.tile j) * scalar (loc j.1) j.2

theorem latticePhase_norm (t : Twist) (a : Site) (i : Orb (Cell L H)) :
    ‖latticePhase t a i‖ = 1 := by
  simp only [latticePhase,norm_mul,norm_inv,Canonical.scalar_norm,displacer_norm,
    seam_norm,← wraps]
  rw [mul_inv,← exp_neg]
  rw [exp_sub,exp_sub,exp_neg]
  field_simp

theorem lattice_read (hv : Low (plane L H t) v) (a : Site) (i : Orb (Cell L H)) :
    Bose.row (shifted t (pos a) i) v =
    latticePhase t a i • Bose.lower (shiftCell (cellOf L H a) i) v := by
  rw [shifted_read,wraps,probe_turn,probe_sample hv]
  simp only [latticePhase,mul_smul]

theorem lattice_removal (hv : Dark t (n+1) v) (a : Site) (i : Orb (Cell L H)) :
    Bose.lower i (slideOp (cell_sends L H t a) (n+1) v) =
      latticePhase t a i • slideOp (cell_sends L H t a) n
        (Bose.lower (shiftCell (cellOf L H a) i) v) := by
  rw [shifted_advance _ hv,lattice_read hv.low,map_smul]


end FCI.Bose.Net
