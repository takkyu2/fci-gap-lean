module

public import FCI.MotionWinding
public import FCI.MotionVacuum

/-!
# Agreement with the physical lattice shift on every lower-band sector
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Screen

variable {θ} {a : Site} {U : EndC L H} {T : Endom L H}
    (h : Acts U (travel L H θ (Z a)))
include h

theorem on_low (i : Index L H) {w : Space L H} (hw : Low θ w) :
    ann i (U w) = (scalarPhase L H θ a * border θ (cellOf L H a) i) •
      U (ann (shiftCell (cellOf L H a) i) w) := by
  let R := travel L H θ (Z a)
  let P := lower L H θ
  have hr : mode (R i) w = mode ((R*P) i) w := by
    rw [mode_mul,mode_apply]
    exact sum_congr rfl fun j _ => congrArg (R i j • ·) (hw.project j).symm
  rw [h.ann,hr,endpoint]
  have he (z : ℂ) (f : Index L H → ℂ) : mode (z • f) = z • mode f := by
    simp only [mode,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul]
  rw [he,LinearMap.smul_apply,hw.project,map_smul]

theorem on_sector (ht : Implements T (shiftCell (cellOf L H a)) (border θ (cellOf L H a)))
    (n : ℕ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w : Space L H, Sector n w → Low θ w → U w = c • T w := by
  have hu := travel_isometry (L := L) (H := H) θ (Z a)
  induction n with
  | zero =>
    obtain ⟨c,hc,he⟩ := vacuum_factor U.toLinearMap (h.conserves hu) (unit_vec h.unit)
    obtain ⟨d,hd,hf⟩ := vacuum_factor T ht.conserves ht.norm
    refine ⟨c/d,by rw [norm_div,hc,hd,div_one],fun w hw _ => ?_⟩
    rw [hf w hw,← mul_smul,div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by simp [hd]))]
    exact he w hw
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨scalarPhase L H θ a*c,by rw [norm_mul,scalar_norm,hc,one_mul],fun w hw hl => ?_⟩
    have hn := mem_sector.mp (ht.conserves.sector _ _ (mem_sector.mpr hw))
    apply sub_eq_zero.mp
    apply ((h.number hu hw).sub (hn.smul _)).separate
    intro i
    have hi (j) : Sector n (ann j w) ∧ Low θ (ann j w) := by
      rw [← hl.project]
      exact ⟨hw.mode _,hl.mode _⟩
    rw [map_sub,map_smul,on_low h _ hl,ht.step,he _ (hi _).1 (hi _).2,
      ← mul_smul,← mul_smul,mul_right_comm,sub_self]

end Motion
end FCI.Box
