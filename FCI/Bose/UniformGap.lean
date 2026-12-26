module

public import FCI.Bose.Pour.Uniform
public import FCI.Bose.Hall

/-!
# Unprojected hard-core bosons at half filling, with the same positive gap on all large tori
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open Box Matrix Berry Level

theorem uniform_gap :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ N : ℕ, L*H = 2*N → 3 ≤ N →
      ∀ μ ∈ Set.Ioc 0 μ₀, ∀ θ : Twist,
      (∀ ψ, 0 ≤ energy (hard L H θ μ N) ψ) ∧
      LinearMap.ker (hard L H θ μ N) = Bose.ground L H θ N ∧
      finrank ℂ (LinearMap.ker (hard L H θ μ N)) = 2 ∧
      (∀ ψ ∈ (Bose.ground L H θ N)ᗮ, μ*d*‖ψ‖^2 ≤ energy (hard L H θ μ N) ψ) ∧
      (∀ ψ, μ*penalty L H N θ ψ ≤ energy (hard L H θ μ N) ψ) := by
  obtain ⟨b,hb,m,hm⟩ := Pour.uniform_penalty
  have hbp := zero_lt_one.trans_le hb
  refine ⟨1/(2*b),1/(25*b),by positivity,by positivity,m,fun L H _ _ hL hH N he hn μ hμ θ => ?_⟩
  have h := hm L H hL hH N he hn θ
  have ht (ψ) := chemical_transfer hb hμ.1 hμ.2 (h ψ).2.1
  have hk : LinearMap.ker (hard L H θ μ N) = Bose.ground L H θ N := by
    ext ψ
    rw [LinearMap.mem_ker]
    refine ⟨fun hψ => ?_,fun hg => parent_kills hg μ⟩
    have hp := ht ψ
    rw [energy,hψ,inner_zero_right,Complex.zero_re] at hp
    exact (penalty_zero he hn).mp (le_antisymm (nonpos_of_mul_nonpos_right hp hμ.1)
      (penalty_nonneg N θ ψ))
  refine ⟨fun ψ => (mul_nonneg hμ.1.le (penalty_nonneg N θ ψ)).trans (ht ψ),hk,
    by rw [hk,ground_two he],fun ψ hψ => ?_,ht⟩
  rw [mul_assoc]
  apply le_trans _ (ht ψ)
  apply mul_le_mul_of_nonneg_left _ hμ.1.le
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact (h ψ).2.2 hψ

theorem uniform_canonical_gap :
    ∃ d > (0:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ N : ℕ, L*H = 2*N → 3 ≤ N →
      ∀ θ : Twist, ∀ μ : ℝ,
      finrank ℂ (canonicalKernel L H θ μ N) = 2 ∧
      ∀ ψ ∈ (canonicalKernel L H θ μ N)ᗮ, Sector N ψ →
        d*‖ψ‖^2 ≤ energy (hard L H θ μ N) ψ := by
  obtain ⟨b,hb,m,hm⟩ := Pour.uniform_penalty
  have hbp := zero_lt_one.trans_le hb
  refine ⟨1/(25*b),by positivity,m,fun L H _ _ hL hH N he hn θ μ =>
    ⟨exact_doublet he hn θ μ,fun ψ hψ hs => ?_⟩⟩
  rw [canonical_eq hn] at hψ
  have h := (hm L H hL hH N he hn θ ψ).2.2 hψ
  rw [penalty,deficit_zero.mpr hs.atLeast,add_zero] at h
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  simpa only [energy,hard,spin_fixed hs] using h

end FCI.Bose
