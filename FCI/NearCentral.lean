module

public import FCI.CloseMap

/-!
# A first-order operator tested between two nearby subspaces
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Fock

variable {L H : ℕ} {V W : Submodule ℂ (Space L H)} {D : Op (Orb (Cell L H))}
    {T : V →ₗ[ℂ] W} {A : EndC L H} {b δ : ℝ}

namespace CloseMap
variable (h : CloseMap T b)
include h

theorem match_readout (ha : ‖A‖ ≤ 1) (w : W) (hw : ‖w.val‖ ≤ 1)
    (f : V) (hf : ‖w.val-f.val‖ ≤ 4*b) :
    ‖(readout W A w).val-(readout V A f).val‖ ≤ 16*b := by
  let y := readout W A w
  let z := readout V A f
  have hb := h.nn
  obtain ⟨g,_,_,hg⟩ := h.pullback y ((readout_norm ha _).trans hw)
  have hi : ‖g.val-z.val‖ ≤ 12*b := by
    apply self_test (by positivity)
    have he := h.readout_error ha w hw f hf (g-z)
    change ‖⟪g.val-z.val,y.val⟫_ℂ-⟪g.val-z.val,z.val⟫_ℂ‖ ≤ _ at he
    have hj : ‖⟪g.val-z.val,g.val⟫_ℂ - ⟪g.val-z.val,y.val⟫_ℂ‖ ≤ ‖g.val-z.val‖*(4*b) := by
      rw [← inner_sub_right]
      exact (norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev ..).le.trans hg) (norm_nonneg _))
    conv_lhs => rw [inner_sub_right]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪g.val-z.val,y.val⟫_ℂ _).trans ?_
    exact (add_le_add hj he).trans_eq (by change _ + ‖g.val-z.val‖ * _ = _; ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ g.val _).trans ((add_le_add hg hi).trans_eq (by ring))

theorem central (ha : ‖A‖ ≤ 1) (hc : Central V A D δ) (hd : 0 ≤ δ)
    (hn : ∀ v, ‖D v‖ ≤ b*‖v‖) (v : V) (w : W) (hv : ‖v.val‖ ≤ 1) (hw : ‖w.val‖ ≤ 1) :
    ‖⟪(readout W A w).val,D v.val⟫_ℂ-⟪w.val,D (readout V A v).val⟫_ℂ‖ ≤
      20*b^2 + 2*δ := by
  obtain ⟨f,_,hf,hf'⟩ := h.pullback w hw
  have hb := h.nn
  have he := (hc f v).trans ((mul_le_of_le_one_right (by positivity) hv).trans
    (mul_le_mul_of_nonneg_left hf hd))
  have hy : ‖⟪(readout W A w).val,D v.val⟫_ℂ-⟪(readout V A f).val,D v.val⟫_ℂ‖ ≤
      16*b*b := by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm ..).trans (mul_le_mul (h.match_readout ha w hw f hf')
      ((hn _).trans (mul_le_of_le_one_right hb hv)) (norm_nonneg _) (by positivity))
  have hz : ‖⟪f.val,D (readout V A v).val⟫_ℂ - ⟪w.val,D (readout V A v).val⟫_ℂ‖ ≤ 4*b*b := by
    rw [norm_sub_rev,← inner_sub_left]
    exact (norm_inner_le_norm ..).trans (mul_le_mul hf'
      ((hn _).trans (mul_le_of_le_one_right hb ((readout_norm ha v).trans hv)))
        (norm_nonneg _) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪(readout V A f).val,D v.val⟫_ℂ _).trans ?_
  exact (add_le_add hy ((norm_sub_le_norm_sub_add_norm_sub _ ⟪f.val,D (readout V A v).val⟫_ℂ
    _).trans (add_le_add he hz))).trans_eq (by ring)

end CloseMap
end FCI.Box.Mesh
