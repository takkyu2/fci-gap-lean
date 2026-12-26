module

public import FCI.FixedData

/-!
# Uniform full Fock and fixed-charge stability at a volume-independent range
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen


open Level

namespace FixedData
variable {K μ δ : ℝ} (P : FixedData K μ δ)
variable {L H N : ℕ} [NeZero L] [NeZero H] {R : ℕ} {s r ε : ℝ}

def Tolerance (r ε : ℝ) : Prop := ∀ L H [NeZero L] [NeZero H] (W : Op (Orb (Cell L H))),
  BallPerturbation r ε W → PathLocal P.data.p.pos (P.data.j/2) W

theorem tolerance (hr : 0 ≤ r) : ∃ ε > 0, P.Tolerance r ε :=
  BallPerturbation.threshold P.data.p.pos (half_pos P.data.threshold) hr

omit [NeZero L] [NeZero H] in
theorem large (hm : P.m₀ ≤ min L H) (hn : L*H = 3*N) : 36 < L*H := by
  obtain ⟨hL,hH⟩ := le_min_iff.mp (P.data.size.trans (P.size.trans hm))
  exact (unrestricted hL hH hn).large

theorem initial (hm : P.m₀ ≤ min L H) (hk : (max L H:ℕ) ≤ K*(min L H:ℕ))
    (hn : L*H = 3*N) : width P.data.b L H ≤ δ/128 ∧ ParentLower L H N μ (2*δ) :=
  (P.data.stable L H N (P.size.trans hm) hk hn).imp_right And.left

theorem island (ht : P.Tolerance r ε) (hm : P.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ K*(min L H:ℕ)) (hn : L*H = 3*N)
    (t : Twist) (hR : P.data.R₀ ≤ R) {W : Op (Orb (Cell L H))}
    (hw : BallPerturbation r ε W) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Island N (width P.data.b L H) δ (cutPath L H R t μ N W s) :=
  P.data.path (P.size.trans hm) hk hn (P.holes L H N hm hk hn t) hR (ht L H W hw) hs

end FixedData

theorem fixed_interval :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    width b L H ≤ μ*d/128 ∧
    ∀ t : Twist, ∀ R ≥ R₀, ∀ W, BallPerturbation r ε W → ∀ s ∈ Set.Icc (0:ℝ) 1,
      let A := cutPath L H R t μ N W s
      Island N (width b L H) (μ*d) A ∧
      ∃ c : ℝ, Levels A c (width b L H) (μ*d) ∧
        Levels (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) A) c (width b L H) (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_data
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk => ?_⟩
  obtain ⟨P⟩ := h μ hu K hk
  refine ⟨P.data.b,P.data.exponent,P.m₀,P.data.R₀,fun r hr => ?_⟩
  obtain ⟨ε,he,ht⟩ := P.tolerance hr
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN
  refine ⟨(P.initial hm hK hN).1,fun t R hR W hw s hs => ?_⟩
  have hi := P.island ht hm hK hN t hR hw hs
  exact ⟨hi,hi.levels hN (P.large hm hN)⟩

end FCI.Box
