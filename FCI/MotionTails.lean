module

public import FCI.MotionBulk
public import FCI.SourceLimit
public import FCI.TailComm

/-!
# Root-scale tails shared by direct and filtered changes
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

variable {ν l : ℝ} {d : ℤ}

theorem slow (h : SqrtTail x d r l M A) (hn : 0 < ν) (hs : ν ≤ r) :
    SqrtTail x d ν l M A := by
  refine ⟨hn,h.one,h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx z hz
  exact ⟨Y,hy,he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (sub_nonneg.mpr hz))) h.nn)⟩

theorem tail_add (h : SqrtTail x d ν l M A) (k : SqrtTail x d ν l N B) :
    SqrtTail x d ν l (M+N) (A+B) := by
  have he := h.sub (k.smul (-1))
  rw [norm_neg,norm_one,one_mul,show (-1:ℂ) • B = -B from neg_one_smul ℂ B,sub_neg_eq_add] at he
  exact he

theorem Series.tail (hr : 0 < r) (h : Series (fast L H hr) x M A) :
    SqrtTail x 0 r 1 M A := by
  induction h with
  | @atom R A hR ha =>
    have hn := le_mul_of_one_le_right (norm_nonneg A) (one_le_exp_iff.mpr
      (show 0 ≤ 4*r*R by positivity))
    refine ⟨hr,le_rfl,hn,fun z hz => ?_⟩
    by_cases he : R ≤ z^2
    · exact ⟨A,ha.mono (sites_mono (inside_mono he x)),by
        rw [sub_self,norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hn) (attenuation_pos ..).le⟩
    refine ⟨0,Supported.zero _ _,?_⟩
    rw [sub_zero,mul_assoc,attenuation,← exp_add]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (show z-1 ≤ 4*R by nlinarith) hr.le]))
  | plus _ _ hi hj => exact tail_add hi hj
  | mono _ he hi => exact hi.mono le_rfl he

end FCI.Radius
