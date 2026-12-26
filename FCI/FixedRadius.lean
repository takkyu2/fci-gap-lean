module

public import FCI.StableScale

/-!
# Uniform stability with only a hole-sector estimate still required
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

variable {K Z δ : ℝ} {q : ℕ}

def width (b : ℝ) (L H : ℕ) := attenuation b (√(min L H:ℕ))

structure StableData (K Z : ℝ) (q : ℕ) (μ δ : ℝ) where
  p : HopRate
  f : Filtering.Window δ
  j : ℝ
  b : ℝ
  m₀ : ℕ
  R₀ : ℕ
  gap : 0 < δ
  threshold : 0 < j
  exponent : 0 < b
  size : 7 ≤ m₀
  radius : ∀ R ≥ R₀, p.loss R ≤ j/2
  stable : ∀ L H N [NeZero L] [NeZero H],
    m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    width b L H ≤ δ/128 ∧ ParentLower L H N μ (2*δ) ∧
    ∀ t, HoleTest L H N t (q+8) Z →
    ∀ W : Op (Orb (Cell L H)), PathLocal p.pos j W → ∃ a ε,
    Guided f p.pos N t (p.base μ) j a ε (width b L H)
      (boundedOp (parent L H t μ N)) (boundedOp W)

theorem stable_interval :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
      ∀ q ≥ 10, ∀ Z ≥ (0:ℝ), Nonempty (StableData K Z q μ (μ*d)) := by
  obtain ⟨μ₁,d,hμ₁,hd,m₁,h₁⟩ := uniform_lower 0
  obtain ⟨μ₂,hμ₂,m₂,h₂⟩ := uniform_relative
  obtain ⟨p⟩ := hopRate
  refine ⟨min μ₁ μ₂,d/2,lt_min hμ₁ hμ₂,half_pos hd,?_⟩
  intro μ hμ K hK q hq Z hZ
  let δ := μ*(d/2)
  have hδ : 0 < δ := mul_pos hμ.1 (half_pos hd)
  obtain ⟨f⟩ := Filtering.window_exists hδ
  obtain ⟨a,ha,b,hb,m₃,h₃⟩ :=
    uniform_readable hK (Radius.finalRate_pos f p.pos (p.base_nn μ))
  obtain ⟨C,hC,hc⟩ := h₂ a ha q hq Z hZ
  have hF := Radius.finalCost_nn f p.pos (p.base_nn μ)
  obtain ⟨j,hj,hj',hs⟩ := strength (div_nonneg hC hμ.1.le) hF
  obtain ⟨m₄,h₄⟩ := large_errors hK hb hδ (mul_nonneg hj.le hF)
  obtain ⟨R₀,hR⟩ := p.radius (half_pos hj)
  refine ⟨p,f,j,b/2,max 7 (max (max m₁ m₂) (max m₃ m₄)),R₀,hδ,hj,half_pos hb,
    le_max_left ..,hR,?_⟩
  intro L H N hL hH hm hk hn
  obtain ⟨hm',h12,h34⟩ := (max_le_iff.mp hm).imp_right max_le_iff.mp
  obtain ⟨hl,hh⟩ := le_min_iff.mp hm'
  have hr := unrestricted hl hh hn
  have hp : ParentLower L H N μ (2*δ) := by
    rw [show 2*δ = μ*d by unfold δ; ring]
    exact h₁ _ (le_of_max_le_left h12) L H N hr μ ⟨hμ.1,(le_min_iff.mp hμ.2).1⟩
  obtain ⟨he,hw⟩ := h₄ L H (le_of_max_le_right h34) hk
  refine ⟨hw,hp,fun t hz W hW => ?_⟩
  have hr' := h₃ L H N (le_of_max_le_left h34) hk hn t
  obtain ⟨hl',hh'⟩ := le_min_iff.mp (le_of_max_le_right h12)
  have hf := (hc L H N hl' hh' hn t μ ⟨hμ.1,(le_min_iff.mp hμ.2).2⟩).2 hz
  exact ⟨_,_,p.guided hn hr.large hδ hp f hj hj' hr' (attenuation_pos ..).le hw he hs hf hW⟩

namespace StableData

variable (P : StableData K Z q μ δ)

theorem guide (hm : P.m₀ ≤ min L H) (hk : (max L H:ℕ) ≤ K*(min L H:ℕ))
    (hn : L*H = 3*N) (hz : HoleTest L H N t (q+8) Z)
    {R : ℕ} (hR : P.R₀ ≤ R) {W : Op (Orb (Cell L H))}
    (hw : PathLocal P.p.pos (P.j/2) W) :
    ∃ a ε, Guided P.f P.p.pos N t (P.p.base μ) P.j a ε (width P.b L H)
      (boundedOp (parent L H t μ N))
      (boundedOp (truncated L H R t μ N - parent L H t μ N + W)) := by
  have hh := (P.p.truncate L H N R t μ).add hw
  exact (P.stable L H N hm hk hn).2.2 t hz _ ⟨hh.1,hh.2.mono
    (by linarith only [P.radius R hR])⟩

theorem path (hm : P.m₀ ≤ min L H) (hk : (max L H:ℕ) ≤ K*(min L H:ℕ))
    (hn : L*H = 3*N) (hz : HoleTest L H N t (q+8) Z)
    {R : ℕ} (hR : P.R₀ ≤ R) {W : Op (Orb (Cell L H))}
    (hw : PathLocal P.p.pos (P.j/2) W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Island N (width P.b L H) δ (cutPath L H R t μ N W s) := by
  obtain ⟨a,ε,hg⟩ := P.guide hm hk hn hz hR hw
  exact (hg.island hs).relax le_rfl (by linarith [hg.small,P.gap])

end StableData
end FCI.Box
