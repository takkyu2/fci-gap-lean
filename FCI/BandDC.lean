module

public import FCI.FermiProjector

/-!
# DC limit through a split band, in the physical occupation basis
-/

@[expose] public section
noncomputable section
open Module Matrix Finset Filter Topology
namespace FCI.Berry
open Box Level

variable {L H N : ℕ} {K : Operators L H} {P : Family L H} {δ : ℝ}

theorem filled (h : SplitTriple N K P δ) (hd : 0 < δ) : FermiProjector K P := by
  refine ⟨h.1,h.2.1,?_,fun t => (h.2.2 t).2.2.2.1,onBand h hd,?_⟩
  · intro t
    obtain ⟨_,_,_,_,_,_,_,_,⟨ha,_⟩,_⟩ := h.2.2 t
    exact ha
  · intro t ha i j hi hj
    obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := h.2.2 t
    have hw : Window ha (δ/2) := (hc.window hd).choose_spec
    exact ((le_abs_self _).trans_lt ((hw i).1 hi)).trans ((hw j).2 hj)

theorem rate_limit (h : SplitTriple N K P δ) (hd : 0 < δ)
    (t : Twist) (ha : (K t).IsSymmetric) :
    Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t)) :=
  (filled h hd).rate_limit t ha

end FCI.Berry

namespace FCI.Box
open Level Berry

/-- At every point of the path, take the zero-rate limit at fixed volume
before averaging. This is the equal-weight response, including all pairs. -/
theorem finite_hall {L H N : ℕ} [NeZero L] [NeZero H]
    (hm : L*H = 3*N) (hs : 36 < L*H) :
    ∃ (μ δ : ℝ) (R₀ : ℕ), 0 < μ ∧ 0 < δ ∧ ∀ R ≥ R₀, ∀ B : Operators L H,
      Allowed B (δ/16) → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let K := fun t => cutPath L H R t μ N (B t) s
      ∃ P : Family L H, SplitTriple N K P δ ∧ chern P = 1 ∧
        (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t))) ∧
        avg (equalHall P) = 1/3 := by
  obtain ⟨μ,δ,R₀,hμ,hd,h⟩ := finite_chern hm hs
  refine ⟨μ,δ,R₀,hμ,hd,fun R hr B hb s hu => ?_⟩
  obtain ⟨P,hp,he,ha⟩ := h R hr B hb s hu
  exact ⟨P,hp,he,rate_limit hp hd,ha⟩

end FCI.Box
