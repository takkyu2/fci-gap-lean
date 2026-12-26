module

public import FCI.CoherentBound
public import FCI.PointwiseHall

/-!
# The physical Hall theorem with two orders of limits
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


open Level Berry _root_.FCI.Frame
open scoped Fin.CommRing

set_option maxHeartbeats 900000 in
/-- The equal mixture has a volume-uniform quadratic error at positive rate.
For an arbitrary triplet superposition the extra term resolves the splitting. -/
theorem coherent_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ ρ > 0, ∃ b > 0, ∃ a > 0, ∃ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ R ≥ R₀, ∃ C > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*(min L H:ℕ))
    let ζ := exp (-a*(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ W : Operators L H, TwistedChange r ε W →
      let K := fun t => truncated L H R t μ N + W t
      ∃ P : Family L H, OccupiedTriple N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 ∧ ∀ t,
          (∃ c : ℝ, FirstFour (K t) c η (μ*d) ∧ FirstFour (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d)) ∧
          let Q := LinearMap.toContinuousLinearMap (P t).toEuclideanLin
          ‖equalHall P t - 1/3‖ ≤ ζ ∧ ‖tripletHall P t - (1/3:ℂ) • Q‖ ≤ ζ ∧
          let T := LinearMap.toContinuousLinearMap (K t)
          let A := fun d => LinearMap.toContinuousLinearMap (current (fun u => matrixOf (K u)) d t).toEuclideanLin
          (∀ h > (0:ℝ),
            (∀ ha : (K t).IsSymmetric, ‖rateHall K t ha h - equalHall P t‖ ≤ C*h^2) ∧
            (h ≤ 1 → ‖Switch.response T (A dx) (A dy) Q h - (1/3:ℂ) • Q‖ ≤ C*(h^2 + ζ/h^2))) ∧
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
  have h₁ := half_pos D.data.gap
  have h₂ := add_nonneg (D.data.p.base_nn μ) zero_le_one
  obtain ⟨a,ha,σ,_,hσ⟩ := Flux.scope h₁ D.data.p.pos h₂ p.radius p.pos κ
  obtain ⟨w⟩ := Filtering.window_exists (half_pos h₁)
  refine ⟨p.ρ,p.radius,p.b,p.pos,min (a/2) p.b/2,half_pos (lt_min (half_pos ha) p.pos),
    D.data.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := D.tolerance hr
  refine ⟨ε,he,fun R hR => ?_⟩
  let u := max 1 (max (2*(R:ℝ)) r)
  let ν := Flux.localCost D.data.p μ ε
  have ht' := Flux.size_drop ha p.pos (Flux.extensive w κ (196*u^2*ν))
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp ((hσ ν u R).and ht')
  refine ⟨_,(Flux.coherent_pos w u ν D.data.p.r (D.data.p.base μ+1)).trans_le
    (Flux.simultaneous_le ..),max p.m₀ m₁,?_⟩
  intro L H N _ _ hm hK hn
  obtain ⟨hm,hs⟩ := max_le_iff.mp hm
  obtain ⟨hx,hy⟩ := hm₁ _ hs
  have hl := D.large (p.size.trans hm) hn
  rw [← mul_div_assoc]
  refine ⟨p.bound L H hm hK,fun W hw => ?_⟩
  obtain ⟨hd,hp⟩ := Flux.threaded_data hw
  obtain ⟨P,hP,hc,hv,hB⟩ := Flux.physical_bulk p ht hm hK hn hR hd hp
  have hu' : 1 ≤ u := le_max_left ..
  have hv' : max (2*(R:ℝ)) r ≤ u := le_max_right ..
  have hc' : 2*(67*(16*u)) < (min L H:ℕ) := by linarith only [hx.radius,hx.clear]
  obtain ⟨Y,hY,he⟩ := Flux.model_local D.data.p ((le_max_left ..).trans hv')
    ((le_max_right ..).trans hv') hc' hn hw μ
  have hq := hx.responses w hK h₁ h₂ hu' ha p.pos hP hB hY he hy
  refine ⟨P,hP,hc,hv,hB.mean,fun t => ?_⟩
  obtain ⟨V,hV,hT⟩ := hB.band t
  obtain ⟨c,hf,hs⟩ := hT.island.levels hn hl
  refine ⟨⟨c,hf.firstFour,hs.firstFour⟩,(hq t).1.1,(hq t).1.2,(hq t).2,fun x O ho => ?_⟩
  change ‖Flux.field P t * O * Flux.field P t - Flux.tr3 (Flux.field P t * O) • Flux.field P t‖ ≤ _
  rw [hV]
  exact hT.local_bound x O (Flux.algebra_car (x := x) ho)

end FCI.Box
