module

public import FCI.Bose.Compact

/-!
# A common chemical interval for the whole hard-core Fock space at fixed volume
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open Box

theorem spin_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (μ : ℝ) (N : ℕ) (ψ : State ι) :
    energy (spinHamiltonian h μ N) ψ =
      energy (hop h) ψ + μ * deficit N ψ - μ * surplus N ψ := by
  rw [energy, spinHamiltonian, LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
    Complex.re_ofReal_mul,charge_cost,energy]
  ring

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem parent_kills {θ : Twist} {ψ : Space L H} (hg : ψ ∈ ground L H θ N) (μ : ℝ) :
    hard L H θ μ N ψ = 0 := by
  have h : Dark θ N ψ := hg
  exact (kernel_fixed h.sector μ).mpr h.low

theorem above_bound (θ : Twist) (N : ℕ) (ψ : State (Orb (Cell L H))) :
    energy (hop (kin L H θ)) (above N ψ) ≤ energy (hop (kin L H θ)) ψ := by
  have h := energy_split (N < ·) (fun v => mask_hop _ v (kin L H θ)) ψ
  conv_rhs => rw [h]
  exact le_add_of_nonneg_right (kinetic_nn θ _)

theorem charge_control (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ θ (ψ : State (Orb (Cell L H))),
      surplus N ψ ≤ b * energy (hop (kin L H θ)) ψ := by
  obtain ⟨δ,hδ,h⟩ := penalty_gap hm hs
  let d := (Fintype.card (Orb (Cell L H)):ℝ)
  refine ⟨max 1 (d/δ),le_max_left _ _,fun θ ψ => ?_⟩
  have ho : above N ψ ∈ (ground L H θ N)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro φ hφ
    exact above_orth (show Dark θ N φ from hφ).sector ψ
  have he := h θ _ ho
  rw [penalty,deficit_zero.mpr (above_dense N ψ),add_zero] at he
  apply (surplus_bound N ψ).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (kinetic_nn θ ψ))
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_assoc,mul_comm (‖_‖^2)]
  exact mul_le_mul_of_nonneg_left (he.trans (above_bound θ N ψ)) (Nat.cast_nonneg _)

/-- The chemical potential is b-dependent, but independent of the twist.
This lemma also exhibits precisely where a volume-uniform estimate on
the excess charge would be used. -/
theorem chemical_transfer {b μ : ℝ} (hb : 1 ≤ b) (hμ : 0 < μ) (hsmall : μ ≤ 1/(2*b))
    {θ : Twist} {ψ : State (Orb (Cell L H))}
    (hh : surplus N ψ ≤ b * energy (hop (kin L H θ)) ψ) :
    μ * penalty L H N θ ψ ≤ energy (hard L H θ μ N) ψ := by
  rw [hard,spin_energy,penalty]
  have he := kinetic_nn θ ψ
  have hh' := (le_div_iff₀ (by linarith : 0 < 2*b)).mp hsmall
  have hm : μ*(1+b) ≤ 1 := by nlinarith
  have ha := mul_le_mul_of_nonneg_right hm he
  linarith [mul_le_mul_of_nonneg_left hh hμ.le]

theorem physical_comparison (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ θ (ψ : State (Orb (Cell L H))),
      μ * penalty L H N θ ψ ≤ energy (hard L H θ μ N) ψ := by
  obtain ⟨b,hb,h⟩ := charge_control hm hs
  have hp : 0 < b := zero_lt_one.trans_le hb
  exact ⟨1/(2*b),by positivity,fun μ hμ hu θ ψ => chemical_transfer hb hμ hu (h θ ψ)⟩

theorem parent_gap (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ μ₀ δ : ℝ, 0 < μ₀ ∧ 0 < δ ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ θ : Twist,
      (∀ ψ, 0 ≤ energy (hard L H θ μ N) ψ) ∧
      LinearMap.ker (hard L H θ μ N) = ground L H θ N ∧
      finrank ℂ (LinearMap.ker (hard L H θ μ N)) = 2 ∧
      (∀ ψ ∈ (ground L H θ N)ᗮ, μ*δ*‖ψ‖^2 ≤ energy (hard L H θ μ N) ψ) := by
  obtain ⟨δ,hδ,hd⟩ := penalty_gap hm hs
  obtain ⟨μ₀,hμ₀,h⟩ := physical_comparison hm hs
  refine ⟨μ₀,δ,hμ₀,hδ,fun μ hμ θ => ?_⟩
  have ht := h μ hμ.1 hμ.2 θ
  have he : LinearMap.ker (hard L H θ μ N) = ground L H θ N := by
    ext ψ
    rw [LinearMap.mem_ker]
    refine ⟨fun hψ => ?_,fun hg => parent_kills hg μ⟩
    have hp := ht ψ
    rw [energy,hψ,inner_zero_right,Complex.zero_re] at hp
    exact (penalty_zero hm hs).mp (le_antisymm (nonpos_of_mul_nonpos_right hp hμ.1)
      (penalty_nonneg N θ ψ))
  refine ⟨fun ψ => (mul_nonneg hμ.1.le (penalty_nonneg N θ ψ)).trans (ht ψ),he,
    by rw [he,ground_two hm],fun ψ hψ => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hd θ ψ hψ) hμ.1.le).trans (ht ψ)

/-- No chemical shift is needed for the canonical gap. -/
theorem canonical_gap (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Twist, ∀ μ : ℝ,
      finrank ℂ (canonicalKernel L H θ μ N) = 2 ∧
      ∀ ψ ∈ (canonicalKernel L H θ μ N)ᗮ, Sector N ψ →
        δ*‖ψ‖^2 ≤ energy (hard L H θ μ N) ψ := by
  obtain ⟨δ,hδ,hd⟩ := penalty_gap hm hs
  refine ⟨δ,hδ,fun θ μ => ⟨exact_doublet hm hs θ μ,fun ψ hψ hn => ?_⟩⟩
  rw [canonical_eq hs] at hψ
  have h := hd θ ψ hψ
  rw [penalty,deficit_zero.mpr hn.atLeast,add_zero] at h
  simpa only [energy,hard,spin_fixed hn] using h


end FCI.Bose
