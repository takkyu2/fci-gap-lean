module

public import FCI.Bose.Spin.Transport
public import FCI.Bose.Spin.Projection

/-!
# Chern number one and exact equal-mixture average for a fixed truncation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Level Berry Fock Matrix
open scoped ContDiff

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


theorem BandFamily.occupied (h : BandFamily N η δ K T) : Short.OccupiedPair N K T := by
  refine ⟨h.smooth,h.path.smooth,fun t => ?_⟩
  have p := h.physical t
  exact ⟨h.first t,h.second t,p.adj,p.idem,p.sector,p.rank,(h.path.island t).charge,
    p.symm,p.toLowest.diagonal _⟩

theorem BandFamily.doublet (h : BandFamily N η δ K T) : Short.Doublet K T := by
  refine ⟨h.smooth,h.path.smooth,fun t => (h.physical t).symm,
    fun t => (h.physical t).idem,fun t => (h.physical t).toLowest.diagonal,?_⟩
  intro t ha i j hi hj
  obtain ⟨c,hc⟩ := (h.physical t).data
  exact (((hc.levels.edges ha i).1 hi).2.trans_lt
    (by linarith [h.path.thin,h.path.gap] : c+η < c+δ)).trans_le ((hc.levels.edges ha j).2 hj)

theorem CarriesFrame.hall (h : CarriesFrame N η δ K) (hn : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ P : Family L H, Short.OccupiedPair N K P ∧ chern P = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (Short.pairRate K t ha) (𝓝[>] 0) (𝓝 (Bose.equalHall P t))) ∧
      avg (Bose.equalHall P) = 1/2 ∧ ∀ t, ∃ c : ℝ,
        FirstThree (K t) c η δ ∧ FirstThree (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (K t)) c η δ := by
  obtain ⟨T,Y,hf⟩ := h
  refine ⟨T,hf.occupied,hf.flux.1,hf.doublet.rate_limit,hf.flux.2,fun t => ?_⟩
  obtain ⟨c,h₁,h₂⟩ := (hf.path.island t).levels hn hs
  exact ⟨c,h₁.firstThree,h₂.firstThree⟩
end

section
/-- All twists of a smooth periodic local perturbation. The DC limit
at each twist precedes the exact finite-volume equal-weight average. -/
theorem fixed_hall :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ κ ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ κ*(min L H:ℕ) → L*H = 2*N →
    let η := exp (-b*√(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ R ≥ R₀, ∀ W : Operators L H, Smooth (fun t => matrixOf (W t)) →
      (∀ t, W (turnX t) = W t ∧ W (turnY t) = W t ∧ BallPerturbation r ε (W t)) →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let K := fun t => Short.path L H R t μ N (W t) s
      ∃ P : Family L H, Short.OccupiedPair N K P ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (Short.pairRate K t ha) (𝓝[>] 0) (𝓝 (Bose.equalHall P t))) ∧
        avg (Bose.equalHall P) = 1/2 ∧ ∀ t, ∃ c : ℝ,
          FirstThree (K t) c η (μ*d) ∧ FirstThree (E := ↥(chargeSpace L H N))
            (compress (chargeSpace L H N) (K t)) c η (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d,hμ,hd,fun μ hu κ hk => ?_⟩
  obtain ⟨D⟩ := h μ hu κ hk
  refine ⟨D.b,D.exponent,D.m₀,D.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := D.tolerance hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN
  exact ⟨(D.initial hm hK hN).1,fun R hR W hw hp s hs =>
    (frame_path ht hm hK hN hR hw hp hs).hall hN (D.large hm hN)⟩

theorem zero_change (L H : ℕ) [NeZero L] [NeZero H] (r : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    Smooth (fun _ : Twist => matrixOf (0 : Module.End ℂ (Space L H))) ∧
    BallPerturbation r ε (0 : Module.End ℂ (Space L H)) :=
  ⟨fun _ _ => contDiff_const, BallPerturbation.zero L H r he⟩
end

end FCI.Bose.Spin
