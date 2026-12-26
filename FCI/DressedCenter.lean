module

public import FCI.DressedLocal
public import FCI.Relative

/-!
# Subtracting the exact triplet compression from a dressed observable
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen Flow

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

section
omit [NeZero L] [NeZero H]

theorem centered_difference (V : Submodule ℂ (Space L H)) (A B : EndC L H) :
    centeredPart V A - centeredPart V B = centeredPart V (A-B) := by
  have he : mean3 V (A-B) = mean3 V A - mean3 V B := by
    rw [mean3_sum,mean3_sum,mean3_sum]
    simp only [sub_apply,inner_sub_right,sum_sub_distrib,mul_sub]
  rw [centeredPart,centeredPart,centeredPart,he,sub_smul,mul_sub,sub_mul]
  abel

theorem centered_norm (hr : finrank ℂ V = 3) (A : EndC L H) :
    ‖centeredPart V A‖ ≤ 2*‖A‖ := by
  rw [centeredPart,two_mul]
  refine (norm_sub_le ..).trans (add_le_add (projection_sandwich V A) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (proj_norm V)).trans (mean3_bound hr A)

def eraseBand (V : Submodule ℂ (Space L H)) (A : EndC L H) :=
  A - mean3 V A • 1 - centeredPart V A

theorem eraseBand_kills (h : Stable V A) : Kills V (eraseBand V A) := by
  intro v hv
  simp only [eraseBand,centeredPart,sub_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.mpr hv,Submodule.starProjection_eq_self_iff.mpr (h v hv),
    sub_self]

theorem eraseBand_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (eraseBand V A) = eraseBand V A := by
  rw [eraseBand,star_sub (A - mean3 V A • 1) (centeredPart V A),
    star_sub A (mean3 V A • 1),star_smul,star_one,mean3_self ha,ha,Box.centered_self ha]

end

structure Readable (V : Submodule ℂ (Space L H)) (ν a ε : ℝ) : Prop where
  rank : finrank ℂ V = 3
  pos : 0 < a
  slower : a ≤ ν
  tiny : ε ≤ attenuation a (√(2*(L+(H:ℝ))))
  scope : ∃ z ≥ (1:ℝ), attenuation ν (z-1) ≤ ε ∧ Blind V (z^2) ε

namespace Readable
variable (h : Readable (ground L H t N) ν a ε)
include h

theorem nn : 0 ≤ ε := by
  obtain ⟨z,_,hz,_⟩ := h.scope
  exact (attenuation_pos ..).le.trans hz

theorem cost (ha : SqrtTail x 0 ν 1 M A) : ‖centeredPart (ground L H t N) A‖ ≤ 6*M*ε := by
  let V := ground L H t N
  obtain ⟨z,hz,he,hb⟩ := h.scope
  obtain ⟨Y,hy,hi,hj⟩ := ha.bounded hz
  have ht := hb.operator h.nn hy.mem
  have hu := (centered_norm h.rank (A-Y)).trans (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left he ha.nn)) (by norm_num))
  rw [← centered_difference] at hu
  have hf := ht.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) h.nn))
  linarith only [hu,hf,norm_le_norm_sub_add (centeredPart V A) (centeredPart V Y)]

theorem tail (ha : SqrtTail x 0 ν 1 M A) :
    SqrtTail x 0 a 1 (8*M) (eraseBand (ground L H t N) A) := by
  let V := ground L H t N
  have hn := ha.nn
  have hi : SqrtTail x 0 a 1 1 (1:EndC L H) :=
    .of_support h.pos le_rfl (.one _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v => by rw [one_apply_eq_self,one_mul])
  have hs := (hi.smul (mean3 V A)).mono le_rfl (show ‖mean3 V A‖*1 ≤ M by
    rw [mul_one]; exact (mean3_bound h.rank A).trans ha.norm)
  have ht := SqrtTail.tiny h.pos (le_refl (1:ℝ)) (by positivity : 0 ≤ 6*M)
    (centered_supported ha.global.conserves N t)
    ((h.cost ha).trans (mul_le_mul_of_nonneg_left h.tiny (by positivity))) x
  exact (((ha.slower h.pos h.slower).sub hs).sub ht).mono le_rfl (by linarith)

end Readable
end FCI.Box
