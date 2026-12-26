module

public import FCI.MotionProjector
public import FCI.ScalarShift

/-!
# Vacuum and creation-annihilation rules for a unitary Fock implementation
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix Flow Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℂ} {G A B : Matrix ι ι ℂ}
   {U : BOp ι} {s : ℝ}

theorem Acts.ann (h : Acts U A) (i : ι) (w : State ι) :
    Fock.ann i (U w) = U (Fock.mode (A i) w) := by
  have he : (1 : Matrix ι ι ℂ) i ᵥ* A = A i :=
    congrFun (Matrix.one_mul A) i
  have hh := h.mode ((1 : Matrix ι ι ℂ) i) w
  rw [he] at hh
  simpa [mode_apply,Matrix.one_apply,ite_smul] using hh

theorem Acts.number (h : Acts U A) (hu : Aᴴ*A=1) {n : ℕ} {w : State ι} (hn : Sector n w) :
    Sector n (U w) := mem_sector.mp ((h.conserves hu).sector _ w (mem_sector.mpr hn))

theorem vacuum_factor (T : Op ι) (ht : Conserves T) (hi : ∀ w, ‖T w‖ = ‖w‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w, Sector 0 w → T w = c • w := by
  let b := vacuum ι
  have hn : b ≠ 0 := by
    intro h
    have hh := congrArg (fun w : State ι => w ∅) h
    simp [b,vacuum] at hh
  have hv := mem_sector.mp (ht.sector 0 _ (mem_sector.mpr (vacuum_sector ι)))
  refine ⟨T b ∅,?_,fun w hw => ?_⟩
  · have he := congrArg norm hv.as_vacuum
    rw [hi,norm_smul] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (he.symm.trans (one_mul _).symm)
  · rw [hw.as_vacuum,map_smul,smul_comm (T b ∅)]
    exact congrArg (w ∅ • ·) hv.as_vacuum

end Motion
end FCI.Box
