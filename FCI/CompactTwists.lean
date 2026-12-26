module

public import FCI.TwistGrid
public import FCI.Frames

/-!
# Uniformity over every real twist at fixed volume
-/

@[expose] public section
noncomputable section
open Metric Real MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem ground_eq_of_hopping (hm : L*H = 3*N) (hs : 36 < L*H)
    {θ η : Twist} (h : hopping L H θ = hopping L H η) :
    ground L H θ N = ground L H η N := by
  rw [← canonical_eq hm hs θ 0,← canonical_eq hm hs η 0,canonicalKernel,canonicalKernel,
    parent,parent,h]

theorem penalty_gap (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Twist, ∀ ψ ∈ (ground L H θ N)ᗮ,
      δ * ‖ψ‖^2 ≤ penalty L H N θ ψ := by
  have hsc (t : Twist) (a : ℂ) (ψ : State (Orb (Cell L H))) :
      penalty L H N t (a • ψ) = ‖a‖^2 * penalty L H N t ψ := by
    rw [penalty,penalty,energy_smul,deficit_smul,mul_add]
  obtain ⟨δ,hδ,h⟩ := common_gap square_compact (penalty_cont L H N)
    (fun t => penalty_nonneg N t) (W := fun t => ground L H t N)
    (fun _ _ => penalty_zero hm hs) (ground_three hm) hsc
  refine ⟨δ,hδ,fun θ ψ hψ => ?_⟩
  obtain ⟨η,hη,he,_⟩ := wrap_box L H θ
  rw [ground_eq_of_hopping hm hs he] at hψ
  rw [penalty,he]
  exact h η hη ψ hψ

omit [NeZero L] [NeZero H] in
theorem density_bound (L H : ℕ) [NeZero L] [NeZero H] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ θ (ψ : State (Orb (Cell L H))) z, z ∈ tile L H 0 →
      density θ ψ z ≤ D*‖ψ‖^2 := by
  let E := State (Orb (Cell L H))
  let S := twistSquare ×ˢ sphere (0:E) 1 ×ˢ tile L H 0
  let f : Twist × E × ℂ → ℝ := fun p => density p.1 p.2.1 p.2.2
  have hc : Continuous f := density_cont continuous_fst continuous_snd.fst continuous_snd.snd
  have hk : IsCompact S := square_compact.prod ((isCompact_sphere _ _).prod (compact_tile ..))
  obtain ⟨C,hc'⟩ := hk.bddAbove_image hc.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun θ ψ z hz => ?_⟩
  by_cases hψ : ψ = 0
  · simp [hψ,density,Jets.pair,Jets.w₂]
  obtain ⟨η,hη,_,he⟩ := wrap_box L H θ
  let a := (‖ψ‖:ℂ)⁻¹
  have ha : 0 < ‖a‖^2 := by
    have : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ))
    positivity
  have hn : ‖a • ψ‖ = 1 := norm_smul_inv_norm hψ
  have hm : (η,a • ψ,z) ∈ S := ⟨hη,mem_sphere.mpr (by rw [dist_zero_right,hn]),hz⟩
  have h : density η (a • ψ) z ≤ max 1 C * ‖a • ψ‖^2 := by
    rw [hn,one_pow,mul_one]
    exact (hc' ⟨_,hm,rfl⟩).trans (le_max_right _ _)
  rw [density_scale,norm_smul,mul_pow,mul_left_comm (max 1 C),density,← he] at h
  exact le_of_mul_le_mul_left h ha

theorem all_density (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ θ (ψ : State (Orb (Cell L H))) z, z ∈ tile L H 0 →
      density θ ψ z ≤ C*(energy (bare (hopping L H θ)) ψ + deficit N ψ) := by
  obtain ⟨δ,hδ,h⟩ := penalty_gap hm hs
  obtain ⟨D,hD,hb⟩ := density_bound L H
  refine ⟨max 1 (D/δ),le_max_left _ _,fun θ ψ z hz => ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ground L H θ N) ψ
  have hu' : ZeroMode θ N u := hu
  rw [density_add hu'.pair,energy_add (bare_adj θ) (ground_bare hm hs hu),
    deficit_add hu'.sector.atLeast]
  apply (hb θ v z hz).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (penalty_nonneg N θ v))
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc,mul_comm (‖v‖^2)]
  exact mul_le_mul_of_nonneg_left (h θ v hv) (by linarith)

end FCI.Box
