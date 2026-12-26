module

public import FCI.HopSum

/-!
# Short nonunitary steps and the compressed observable
-/

@[expose] public section
noncomputable section
open Module
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Fock

variable {L H : ℕ} {V W : Submodule ℂ (Space L H)}
    {T : V →ₗ[ℂ] W} {A : EndC L H} {b : ℝ}

structure CloseMap (T : V →ₗ[ℂ] W) (b : ℝ) : Prop where
  nn : 0 ≤ b
  small : b ≤ 1/4
  rank : finrank ℂ V = finrank ℂ W
  near : ∀ v, ‖(T v).val-v.val‖ ≤ 2*b*‖v.val‖

namespace CloseMap
variable (h : CloseMap T b)
include h

theorem upper (v : V) : ‖(T v).val‖ ≤ 2*‖v.val‖ := by
  linarith only [norm_le_norm_sub_add (T v).val v.val,h.near v,
    mul_le_mul_of_nonneg_right h.small (norm_nonneg v.val),norm_nonneg v.val]

theorem lower (v : V) : ‖v.val‖ ≤ 2*‖(T v).val‖ := by
  have he := norm_le_norm_sub_add v.val (T v).val
  rw [norm_sub_rev] at he
  linarith only [he,h.near v,mul_le_mul_of_nonneg_right h.small (norm_nonneg v.val)]

theorem onto : Function.Surjective T := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.rank).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hh : ‖v‖ ≤ 2*‖T v‖ := h.lower v
  rw [hv,norm_zero,mul_zero] at hh
  exact norm_eq_zero.mp (hh.antisymm (norm_nonneg v))

theorem pullback (w : W) (hw : ‖w.val‖ ≤ 1) :
    ∃ v : V, T v = w ∧ ‖v.val‖ ≤ 2 ∧ ‖w.val-v.val‖ ≤ 4*b := by
  obtain ⟨v,rfl⟩ := h.onto w
  have hv := (h.lower v).trans (by linarith : 2*‖(T v).val‖ ≤ 2)
  exact ⟨v,rfl,hv,by linarith only [h.near v,mul_le_mul_of_nonneg_left hv h.nn]⟩

theorem readout_error (ha : ‖A‖ ≤ 1) (w : W) (hw : ‖w.val‖ ≤ 1)
    (f : V) (hf : ‖w.val-f.val‖ ≤ 4*b) (v : V) :
    ‖⟪v.val,(readout W A w).val⟫_ℂ-⟪v.val,(readout V A f).val⟫_ℂ‖ ≤ ‖v.val‖*(8*b) := by
  have hb := h.nn
  have hy := (readout_norm ha w).trans hw
  have hy' := (A.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ha)
  have hx {y : Space L H} (hn : ‖y‖ ≤ 1) :
      ‖⟪(T v).val,y⟫_ℂ - ⟪v.val,y⟫_ℂ‖ ≤ 2*b*‖v.val‖ := by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (h.near v))
  have hz : ‖⟪v.val,A w.val⟫_ℂ - ⟪v.val,A f.val⟫_ℂ‖ ≤ ‖v.val‖*(4*b) := by
    rw [← inner_sub_right,← map_sub]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hf)) (norm_nonneg _))
  have he := hx hy
  rw [readout_inner,norm_sub_rev] at he
  rw [readout_inner v]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪(T v).val,A w.val⟫_ℂ _).trans ?_
  exact (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ ⟪v.val,A w.val⟫_ℂ _).trans
    (add_le_add (hx hy') hz))).trans_eq (by ring)

end CloseMap
end FCI.Box.Mesh
