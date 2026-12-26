module

public import FCI.ChargeFilter

/-!
# A chemical potential common to the whole twist torus of a fixed box

The comparison uses the positive and negative parts of the charge
separately. A one-sided estimate on the whole vector would lose a
factor of the small chemical potential in the deficient sectors.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charge_cost (N : ℕ) (ψ : State ι) :
    (⟪ψ, charge ι ψ - (N:ℂ) • ψ⟫_ℂ).re = surplus N ψ - deficit N ψ := by
  rw [PiLp.inner_apply,Complex.re_sum,surplus,deficit,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have he : (s.card:ℝ)-N = ((s.card-N:ℕ):ℝ)-((N-s.card:ℕ):ℝ) := by
    rcases le_total s.card N with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h];ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h];ring
  rw [PiLp.sub_apply,charge_at,PiLp.smul_apply,smul_eq_mul,RCLike.inner_apply,
    ← sub_mul,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.mul_re,Complex.sub_re,Complex.natCast_re,Complex.natCast_re,
    Complex.ofReal_re,Complex.ofReal_im,he]
  ring

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem physical_energy (h : Hopping X) (μ : ℝ) (N : ℕ) (ψ : State (Orb X)) :
    energy (physical h μ N) ψ =
      energy (bare h) ψ + μ * deficit N ψ - μ * surplus N ψ := by
  rw [energy, physical, LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
    Complex.re_ofReal_mul,charge_cost,energy]
  ring

end FCI.Fock

namespace FCI.Box
open Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem above_bound (θ : Twist) (N : ℕ) (ψ : State (Orb (Cell L H))) :
    energy (bare (hopping L H θ)) (above N ψ) ≤ energy (bare (hopping L H θ)) ψ := by
  have h := energy_split (N < ·) (mask_bare _ (hopping L H θ)) ψ
  conv_rhs => rw [h]
  exact le_add_of_nonneg_right (bare_nonneg θ _)

theorem charge_control (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ θ (ψ : State (Orb (Cell L H))),
      surplus N ψ ≤ b * energy (bare (hopping L H θ)) ψ := by
  obtain ⟨δ,hδ,h⟩ := penalty_gap hm hs
  let d := (Fintype.card (Orb (Cell L H)):ℝ)
  refine ⟨max 1 (d/δ),le_max_left _ _,fun θ ψ => ?_⟩
  have ho : above N ψ ∈ (ground L H θ N)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro φ hφ
    exact above_orth (show ZeroMode θ N φ from hφ).sector ψ
  have he := h θ _ ho
  rw [penalty,deficit_zero.mpr (above_dense N ψ),add_zero] at he
  apply (surplus_bound N ψ).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (bare_nonneg θ ψ))
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc,mul_comm (‖_‖^2)]
  exact mul_le_mul_of_nonneg_left (he.trans (above_bound θ N ψ)) (Nat.cast_nonneg _)

/-- The chemical potential is b-dependent, but independent of the twist.
This lemma also exhibits precisely where a volume-uniform estimate on
the excess charge would be used. -/
theorem chemical_transfer {b μ : ℝ} (hb : 1 ≤ b) (hμ : 0 < μ) (hsmall : μ ≤ 1/(2*b))
    {θ : Twist} {ψ : State (Orb (Cell L H))}
    (hh : surplus N ψ ≤ b * energy (bare (hopping L H θ)) ψ) :
    μ * penalty L H N θ ψ ≤ energy (parent L H θ μ N) ψ := by
  rw [parent,physical_energy,penalty]
  have he := bare_nonneg θ ψ
  have hh' := (le_div_iff₀ (by linarith : 0 < 2*b)).mp hsmall
  have hm : μ*(1+b) ≤ 1 := by nlinarith
  have ha := mul_le_mul_of_nonneg_right hm he
  linarith [mul_le_mul_of_nonneg_left hh hμ.le]

theorem physical_comparison (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ θ (ψ : State (Orb (Cell L H))),
      μ * penalty L H N θ ψ ≤ energy (parent L H θ μ N) ψ := by
  obtain ⟨b,hb,h⟩ := charge_control hm hs
  have hp : 0 < b := zero_lt_one.trans_le hb
  exact ⟨1/(2*b),by positivity,fun μ hμ hu θ ψ => chemical_transfer hb hμ hu (h θ ψ)⟩

end FCI.Box
