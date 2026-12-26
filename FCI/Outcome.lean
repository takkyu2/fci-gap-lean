module

public import FCI.Detector

/-!
# Exact, unnormalised detection outcomes without a positive detection floor
-/

@[expose] public section
noncomputable section
open Module Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Op ι}

def miss (L : Op ι) (c : ℝ) : Op ι :=
  LinearMap.id - (c:ℂ) • (LinearMap.adjoint L).comp L

theorem miss_at (L : Op ι) (c : ℝ) (v : State ι) :
    miss L c v = v - (c:ℂ) • LinearMap.adjoint L (L v) := rfl

theorem miss_symm (L : Op ι) (c : ℝ) : LinearMap.adjoint (miss L c) = miss L c := by
  rw [miss,map_sub,LinearMap.adjoint_id,map_smulₛₗ,LinearMap.adjoint_comp]
  simp

theorem Scaled.square (h : Scaled L) :
    ∃ u : ℝ, ∀ v, ‖LinearMap.adjoint L (L v)‖^2 = u * ‖L v‖^2 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,fun v => ?_⟩
  have he := LinearMap.adjoint_inner_left L (LinearMap.adjoint L (L v)) (L v)
  rw [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow, mul_comm z] at he
  change ((‖LinearMap.adjoint L (L v)‖^2:ℝ):ℂ) = ((‖L v‖^2:ℝ):ℂ) * z at he
  rw [mul_comm z.re]
  simpa only [Complex.ofReal_re,Complex.re_ofReal_mul] using congrArg Complex.re he

theorem Scaled.rate (h : Scaled L) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ v, ‖LinearMap.adjoint L v‖^2 ≤ B * ‖v‖^2) :
    ∃ u ∈ Set.Icc 0 B, ∀ v, ‖LinearMap.adjoint L (L v)‖^2 = u * ‖L v‖^2 := by
  obtain ⟨u,he⟩ := h.square
  by_cases hz : ∀ v, L v = 0
  · exact ⟨0,⟨le_rfl,hb⟩,fun v => by simp [hz]⟩
  push Not at hz
  obtain ⟨v,hv⟩ := hz
  have hp : 0 < ‖L v‖^2 := pow_pos (norm_pos_iff.mpr hv) _
  refine ⟨u,⟨nonneg_of_mul_nonneg_left ?_ hp,le_of_mul_le_mul_right ?_ hp⟩,he⟩
  · rw [← he]
    exact sq_nonneg _
  · rw [← he]
    exact hu _

omit [Fintype ι] [DecidableEq ι] in
theorem rate_choice {u τ : ℝ} (ht : 0 < τ) (hl : τ*u ≤ 1) :
    ∃ c ∈ Set.Icc 0 τ, 2*c-c^2*u = τ := by
  let s := √(1-τ*u)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hx : s^2 = 1-τ*u := sq_sqrt (sub_nonneg.mpr hl)
  have hp : 0 < 1+s := by positivity
  refine ⟨τ/(1+s),⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩,?_⟩
  · nlinarith
  · field_simp
    nlinarith [congrArg (τ * ·) hx]

theorem Scaled.outcomes (h : Scaled L) {B τ : ℝ} (hb : 0 ≤ B)
    (hu : ∀ v, ‖LinearMap.adjoint L v‖^2 ≤ B * ‖v‖^2)
    (ht : 0 < τ) (hl : τ*B ≤ 1) :
    ∃ c ∈ Set.Icc 0 τ, ∀ v, ‖miss L c v‖^2 + τ*‖L v‖^2 = ‖v‖^2 := by
  obtain ⟨u,hi,he⟩ := h.rate hb hu
  obtain ⟨c,hc,hx⟩ := rate_choice ht ((mul_le_mul_of_nonneg_left hi.2 ht.le).trans hl)
  refine ⟨c,hc,fun v => ?_⟩
  rw [miss_at,norm_sub_sq (𝕜 := ℂ),norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,he,
    inner_smul_right,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow]
  change _ - 2 * (↑c * (↑(‖L v‖^2):ℂ)).re + _ + _ = _
  rw [Complex.re_ofReal_mul,Complex.ofReal_re]
  linear_combination -‖L v‖^2 * hx

end FCI.Fock
