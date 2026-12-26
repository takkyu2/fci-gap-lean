module

public import FCI.Deficit

/-!
# The finite comparison before taking any uniform limit

The order of the quantifiers in fixed_comparison is important. The
constant is common to the full Fock space of one box at one twist.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ}

theorem joint_density (θ : Twist) :
    Continuous (Function.uncurry (density (L := L) (H := H) θ)) := by
  have hc (j : ℕ) : Continuous (fun w => LinearMap.toContinuousLinearMap (modes L H θ w j)) :=
    continuous_iff_continuousAt.mpr fun z => (derivative_mode (row_diff θ) j z).continuousAt
  have hd : Continuous (fun t : State (Orb (Cell L H)) × ℂ => Jets.pair (row θ) t.1 t.2) :=
    ((hc 0).comp continuous_snd).clm_apply (((hc 1).comp continuous_snd).clm_apply continuous_fst)
  exact ((continuous_const.mul (continuous_snd.norm.pow 2)).rexp).mul (hd.norm.pow 2)

theorem density_scale (θ : Twist) (a : ℂ) (ψ : State (Orb (Cell L H))) (z : ℂ) :
    density θ (a • ψ) z = ‖a‖^2 * density θ ψ z := by
  simp only [density, Jets.pair, w₂, map_smul, norm_smul, mul_pow]
  ring

theorem density_add {θ : Twist} {φ : State (Orb (Cell L H))}
    (h : ∀ z, Jets.pair (row θ) φ z = 0) (ψ : State (Orb (Cell L H))) (z : ℂ) :
    density θ (φ+ψ) z = density θ ψ z := by
  have hh : Jets.pair (row θ) (φ+ψ) z = Jets.pair (row θ) φ z + Jets.pair (row θ) ψ z := by
    simp only [Jets.pair, w₂, map_add]
  rw [density, hh, h, zero_add, density]

variable [NeZero L] [NeZero H]

theorem bare_adj (θ : Twist) :
    LinearMap.adjoint (bare (hopping L H θ)) = bare (hopping L H θ) := by
  simp [bare,dΓ_adj,repulsion_adj,(hopping_hermitian θ).eq]

theorem bounded_density (N : ℕ) (hs : L*H+12 < 4*N) (θ : Twist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ψ : State (Orb (Cell L H))) z, z ∈ tile L H 0 →
      density θ ψ z ≤ C*(energy (bare (hopping L H θ)) ψ + deficit N ψ) := by
  let A := bare (hopping L H θ)
  let W := LinearMap.ker A ⊓ denseSubspace N
  apply compact_compare (W := W) (q := fun ψ => energy A ψ + deficit N ψ)
    (b := density θ) (compact_tile L H 0) ((energy_cont _).add (deficit_cont _))
    (fun ψ => add_nonneg (bare_nonneg θ ψ) (deficit_nonneg N ψ)) _ _ _ (joint_density θ)
    _ (density_scale θ)
  · intro φ he
    have h1 : energy A φ = 0 := by
      linarith [show 0 ≤ energy A φ from bare_nonneg θ φ, deficit_nonneg N φ]
    exact ⟨(bare_kernel θ φ).mpr ((energy_zero θ φ).mp h1),
      deficit_zero.mp (by linarith : deficit N φ = 0)⟩
  · rintro φ ⟨hφ,hn⟩ ψ
    unfold A
    rw [energy_add (bare_adj θ) (show bare (hopping L H θ) φ = 0 from hφ),
      deficit_add (show AtLeast N φ from hn)]
  · intro a ψ
    rw [energy_smul, deficit_smul, mul_add]
  · rintro φ ⟨hφ,hn⟩
    exact density_add (contact_zero.mp ((physical_kernel hs hn θ).mp hφ).2)

theorem integrate_density {N : ℕ} {C : ℝ} {θ : Twist} {ψ : State (Orb (Cell L H))}
    (hd : ∀ z, z ∈ tile L H 0 →
      density θ ψ z ≤ C*(energy (bare (hopping L H θ)) ψ + deficit N ψ)) :
    contact θ ψ ≤ max 1 (2*L*H*C)*(energy (bare (hopping L H θ)) ψ + deficit N ψ) := by
  let q := energy (bare (hopping L H θ)) ψ + deficit N ψ
  have hq : 0 ≤ q := add_nonneg (bare_nonneg θ ψ) (deficit_nonneg N ψ)
  have hi : IntegrableOn (fun _ : ℂ => C*q) (tile L H 0) :=
    ContinuousOn.integrableOn_compact (compact_tile ..) continuousOn_const
  have hh := setIntegral_mono_on (density_integrable θ ψ) hi
    (compact_tile L H 0).measurableSet hd
  rw [setIntegral_const, area, smul_eq_mul] at hh
  rw [contact]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2/π)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  apply le_of_eq
  field_simp

theorem fixed_comparison (N : ℕ) (hs : L*H+12 < 4*N) (θ : Twist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ψ : State (Orb (Cell L H)),
      contact θ ψ ≤ C*(energy (bare (hopping L H θ)) ψ + deficit N ψ) := by
  obtain ⟨C,hc,hd⟩ := bounded_density N hs θ
  exact ⟨max 1 (2*L*H*C),le_max_left _ _,fun ψ => integrate_density (hd ψ)⟩

theorem bare_le_samples {θ : Twist} {ψ : State (Orb (Cell L H))} (hl : Low θ ψ) :
    energy (bare (hopping L H θ)) ψ ≤ samples (lower L H θ) ψ := by
  rw [bare_energy, energy, hl.hopping_zero,
    inner_zero_right, Complex.zero_re, zero_add, empty_upper (lower_proj θ) (low_iff.mp hl)]
  apply le_div_iff₀ scale_pos |>.mpr
  apply mul_le_of_le_one_right (repulsion_pos _)
  unfold pairScale frameFloor
  rw [div_le_one (by norm_num : (0:ℝ) < (967/1000)^2)]
  linarith [weight_range.2, sq_nonneg p₁]

/-- The finite, twist-dependent version of (O5), including deficient sectors. -/
theorem fixed_O5 (N : ℕ) (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (ψ : State (Orb (Cell L H))),
      Sector n ψ → Low θ ψ →
      contact θ ψ ≤ C*(samples (lower L H θ) ψ + ((N-n:ℕ):ℝ)*‖ψ‖^2) := by
  obtain ⟨C,hC,h⟩ := fixed_comparison (L := L) (H := H) N (by omega) θ
  refine ⟨C,hC,fun n ψ hn hl => ?_⟩
  apply (h ψ).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [hn.deficit_eq,add_le_add_iff_right]
  exact bare_le_samples hl

end FCI.Box
