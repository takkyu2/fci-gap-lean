module

public import FCI.NarrowReadout

/-!
# Uniform exponential bounds for the occupied physical triplet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


open Level Berry SpectralBand _root_.FCI.Frame
open scoped Fin.CommRing

/-- A single hopping cutoff suffices. The spectral width and local
distinguishability decay exponentially in the shorter side. -/
theorem exponential_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ R ≥ R₀, ∀ W : Operators L H, Smooth (fun t => matrixOf (W t)) →
      (∀ t, W (turnX t) = W t ∧ W (turnY t) = W t ∧ LocalChange r ε (W t)) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := fun t => cutPath L H R t μ N (W t) s
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          (∃ c : ℝ, FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (ann i) ∨
               B = LinearMap.toContinuousLinearMap (create i))} →
            ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d/2,hμ,half_pos hd,fun μ hu κ hk => ?_⟩
  obtain ⟨D⟩ := h μ hu κ hk
  obtain ⟨p⟩ := D.accuracy
  refine ⟨p.ρ,p.radius,p.b,p.pos,p.m₀,D.data.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := D.tolerance hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hn
  have hl := p.size.trans hm
  have hs' := D.large hl hn
  rw [← mul_div_assoc]
  refine ⟨p.bound L H hm hK,fun R hR W hw hp s hs => ?_⟩
  obtain ⟨P,Y,hf⟩ := frame_path ht hl hK hn hR hw hp hs
  refine ⟨P,hf.triple,hf.flux.1,hf.fermi.rate_limit,hf.flux.2,fun t => ?_⟩
  obtain ⟨T,hT⟩ := p.all ht L H N hm hK hn t R hR _ (hp t).2.2 s hs
  obtain ⟨c,ha,hb⟩ := hT.island.levels hn hs'
  exact ⟨⟨c,ha.firstFour,hb.firstFour⟩,hT.readout
    ((charge_dimension hn hs').trans_le (chargeSpace L H N).finrank_le)
    (hf.physical t).toLowest⟩

end FCI.Box
