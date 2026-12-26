module

public import FCI.Bose.Spin.Period

/-!
# Uniform open spin phase with pointwise response at fixed hopping range
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)
open Box.Flux (unitHall rotation_periodic period_cell factor cover current_cost Scope scope)

section
open Level Berry _root_.FCI.Frame
open scoped Fin.CommRing

/-- The allowed twists are nonempty. At the origin they realize the full
charge-preserving perturbation ball without a loss of radius or strength. -/
theorem local_threading (L H : ℕ) [NeZero L] [NeZero H] (r ε : ℝ) (he : 0 ≤ ε) :
    ThreadedChange r ε (fun _ => (0 : Module.End ℂ (Space L H))) ∧
    ∀ V : Module.End ℂ (Space L H), BallPerturbation r ε V ↔
      ∃ W : Operators L H, ThreadedChange r ε W ∧ W 0 = V := by
  refine ⟨threaded_zero he,fun V => ⟨thread_extension,?_⟩⟩
  rintro ⟨W,hW,rfl⟩
  exact ((threaded_data hW).2 0).2.2

set_option maxHeartbeats 600000 in
/-- One fixed finite range, all real twists. The doublet average is exact
after integrating in the two twists. The pointwise error is exponential. -/
theorem pointwise_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ a > 0, ∃ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ R ≥ R₀, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 2*N →
    let η := exp (-b*(min L H:ℕ))
    let ζ := exp (-a*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ W : Operators L H, ThreadedChange r ε W →
      let K := fun t => Short.truncated L H R t μ N + W t
      ∃ P : Family L H, Short.OccupiedPair N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (Short.pairRate K t ha) (𝓝[>] 0) (𝓝 (Bose.equalHall P t))) ∧
        avg (Bose.equalHall P) = 1/2 ∧ ∀ t,
          (∃ c : ℝ, FirstThree (K t) c η (μ*d) ∧ FirstThree (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ‖Bose.equalHall P t - 1/2‖ ≤ ζ ∧ ‖doubletHall P t - (1/2:ℂ) • Q‖ ≤ ζ ∧
          ∀ (x : Cell L H) (O : Space L H →L[ℂ] Space L H),
            O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
              ‖Z z‖ ≤ ρ*(min L H:ℕ) ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
              (B = LinearMap.toContinuousLinearMap (Bose.lower i) ∨
               B = LinearMap.toContinuousLinearMap (Bose.raise i))} →
            ‖Q*O*Q - ((2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d/2,hμ,half_pos hd,fun μ hu κ hk => ?_⟩
  obtain ⟨D⟩ := h μ hu κ hk
  obtain ⟨p⟩ := D.accuracy
  have h₁ := half_pos D.gap
  have h₂ := add_nonneg (base_nn D.p μ) zero_le_one
  obtain ⟨a,ha,σ,_,hσ⟩ := Box.Flux.scope h₁ D.p.pos h₂ p.radius p.pos κ
  refine ⟨p.ρ,p.radius,p.b,p.pos,a/2,half_pos ha,D.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := D.tolerance hr
  refine ⟨ε,he,fun R hR => ?_⟩
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp (hσ (localCost D.p μ ε) r R)
  refine ⟨max p.m₀ m₁,?_⟩
  intro L H N _ _ hm hK hn
  obtain ⟨hm,hs⟩ := max_le_iff.mp hm
  have hx := hm₁ _ hs
  have hl := D.large (p.size.trans hm) hn
  rw [← mul_div_assoc]
  refine ⟨p.bound L H hm hK,fun W hw => ?_⟩
  obtain ⟨hd,hp⟩ := threaded_data hw
  obtain ⟨P,hP,hc,hv,hB⟩ := physical_bulk p ht hm hK hn hR hd hp
  obtain ⟨Y,hy,hY⟩ := model_terms D.p hx.range hx.radius hx.clear hn hw μ
  obtain ⟨_,hz⟩ := hx.time
  have hq := control_deviation hz hK hx.large h₁ h₂ hx.inside hx.clear hP hB hy hY hx.decay
  refine ⟨P,hP,hc,hv,hB.mean,fun t => ?_⟩
  obtain ⟨V,hV,hT⟩ := hB.band t
  obtain ⟨c,hf,hs⟩ := hT.island.levels hn hl
  refine ⟨⟨c,hf.firstThree,hs.firstThree⟩,(hq t).1,(hq t).2,fun x O ho => ?_⟩
  change ‖Box.Flux.field P t * O * Box.Flux.field P t - tr2 (Box.Flux.field P t * O) • Box.Flux.field P t‖ ≤ _
  rw [hV]
  exact hT.local_bound x O (algebra_spin (x := x) ho)
end

end Response

end FCI.Bose.Spin
