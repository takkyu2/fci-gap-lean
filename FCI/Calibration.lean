module

public import FCI.LocalError

/-!
# The exact physical readout of the first two centred jets
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace FCI.Box
open Fock Jets _root_.FCI.Frame

variable {L H : ℕ} (t : Twist) (x : Cell L H)

def boost (i : Fin 2) := (√frameFloor:ℂ) / c i

theorem boost_ne (i : Fin 2) : boost i ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (by norm_num [frameFloor] : 0 < frameFloor)).ne') (c_ne _)

theorem local_base :
    localJet t x 0 0 = boost 0 • mode (lower L H t (x,0)) := by
  have h (p) : localRow t x p 0 = boost 0 * lower L H t (x,0) p := by
    rw [localRow,unscaled_zero,boost]
    ring
  simp only [localJet,jets,iteratedDeriv_zero,h,mode,smul_sum,mul_smul]

theorem local_next :
    localJet t x 0 1 = boost 1 • mode (lower L H t (x,1)) := by
  have h (p) : deriv (localRow t x p) 0 = boost 1 * lower L H t (x,1) p := by
    unfold localRow
    rw [((unscaled_deriv t x p).const_mul (√frameFloor:ℂ)).deriv,boost]
    ring
  simp only [localJet,jets,iteratedDeriv_one,h,mode,smul_sum,mul_smul]

variable [NeZero L] [NeZero H] (s : Site)

def undo (t : Twist) (x : Cell L H) (s : Site) (i : Fin 2) :=
  (bridge t x s 0 * boost i)⁻¹

def undoSize (s : Site) (i : Fin 2) :=
  (exp (‖Z s‖^2/2) * ‖boost i‖)⁻¹

theorem undo_norm (i : Fin 2) : ‖undo t x s i‖ = undoSize s i := by
  simp [undo,norm_inv,bridge_norm,undoSize]

theorem undo_zero :
    undo t x s 0 • localJet t x (Z s) 0 = mode (lower L H t (land x s,0)) := by
  have hn : bridge t x s 0 ≠ 0 := norm_pos_iff.mp (by rw [bridge_norm]; exact exp_pos _)
  have he := move_base t x s 0
  rw [zero_add,local_base] at he
  rw [undo,he,← mul_smul (bridge t x s 0),inv_smul_smul₀ (mul_ne_zero hn (boost_ne 0))]

theorem undo_one :
    undo t x s 1 • localJet t x (Z s) 1 +
      (-undo t x s 1 * conj (Z s)) • localJet t x (Z s) 0 =
    mode (lower L H t (land x s,1)) := by
  have hn : bridge t x s 0 ≠ 0 := norm_pos_iff.mp (by rw [bridge_norm]; exact exp_pos _)
  have h0 := move_base t x s 0
  have h1 := move_linear t x s 0
  rw [zero_add] at h0
  rw [zero_add,local_next,smul_add,smul_comm (bridge t x s 0) (conj (Z s)),
    ← h0,← mul_smul] at h1
  rw [h1,smul_add,neg_mul,neg_smul,mul_smul (undo _ _ _ _),add_assoc,add_neg_cancel,
    add_zero,undo,inv_smul_smul₀ (mul_ne_zero hn (boost_ne 1))]

theorem read_zero (v : Space L H) :
    ann (land x s,0) v = undo t x s 0 • localJet t x (Z s) 0 v +
      mode ((1-lower L H t) (land x s,0)) v := by
  rw [Fock.split (lower L H t),LinearMap.add_apply,← undo_zero t x s,LinearMap.smul_apply]

theorem read_one (v : Space L H) :
    ann (land x s,1) v = undo t x s 1 • localJet t x (Z s) 1 v +
      (-undo t x s 1 * conj (Z s)) • localJet t x (Z s) 0 v +
      mode ((1-lower L H t) (land x s,1)) v := by
  rw [Fock.split (lower L H t),LinearMap.add_apply,← undo_one t x s,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply]

end FCI.Box
