module

public import FCI.MovingHall

/-!
# A fixed hopping cutoff with a common gap, unit Chern number and fractional average
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
open SpectralBand


/-- All twists of a smooth periodic local perturbation. The DC limit
at each twist precedes the exact finite-volume equal-weight average. -/
theorem fixed_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*√(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ R ≥ R₀, ∀ W : Operators L H, Smooth (fun t => matrixOf (W t)) →
      (∀ t, W (turnX t) = W t ∧ W (turnY t) = W t ∧ LocalChange r ε (W t)) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := fun t => cutPath L H R t μ N (W t) s
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t, ∃ c : ℝ,
          FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d,hμ,hd,fun μ hu κ hk => ?_⟩
  obtain ⟨D⟩ := h μ hu κ hk
  refine ⟨D.data.b,D.data.exponent,D.m₀,D.data.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := D.tolerance hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN
  exact ⟨(D.initial hm hK hN).1,fun R hR W hw hp s hs =>
    (frame_path ht hm hK hN hR hw hp hs).hall hN (D.large hm hN)⟩

theorem zero_change (L H : ℕ) [NeZero L] [NeZero H] (r : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    Smooth (fun _ : Twist => matrixOf (0 : Module.End ℂ (Space L H))) ∧
    LocalChange r ε (0 : Module.End ℂ (Space L H)) :=
  ⟨fun _ _ => contDiff_const, BallPerturbation.zero L H r he⟩

end FCI.Box
