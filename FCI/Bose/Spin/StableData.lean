module

public import FCI.Bose.Spin.Island
public import FCI.FixedRadius

/-!
# Uniform thresholds for cutting the hopping and varying all local terms
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
open Filtering Level
variable {K μ δ r ε : ℝ} {L H N R : ℕ} [NeZero L] [NeZero H]
variable {t : Twist} {s : ℝ} {W : Op (Orb (Cell L H))}

structure FixedData (K μ δ : ℝ) where
  p : Short.Rate
  f : Window δ
  j : ℝ
  b : ℝ
  m₀ : ℕ
  R₀ : ℕ
  gap : 0 < δ
  threshold : 0 < j
  exponent : 0 < b
  size : 3 ≤ m₀
  radius : ∀ R ≥ R₀, loss p R ≤ j/2
  initial : ∀ {L H N : ℕ} [NeZero L] [NeZero H],
    m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
      width b L H ≤ δ/128 ∧ ∀ t, Flow.Floor (Bose.ground L H t N) δ (boundedOp (hard L H t μ N))
  stable : ∀ {L H N : ℕ} [NeZero L] [NeZero H],
    m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
    ∀ (t : Twist) (W : Op (Orb (Cell L H))), PathLocal p.pos j W → ∃ a ε,
      Guided f p.pos N t (base p μ) j a ε (width b L H)
        (boundedOp (hard L H t μ N)) (boundedOp W)

theorem fixed_data :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
      Nonempty (FixedData K μ (μ*d)) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := uniform_form le_rfl
  obtain ⟨p⟩ := Short.rates
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk => ?_⟩
  have hδ := mul_pos hu.1 hd
  obtain ⟨f⟩ := Filtering.window_exists hδ
  obtain ⟨a,ha,b,hb,i,hi⟩ := uniform_readable hk
    (Radius.finalRate_pos f p.pos (base_nn p μ))
  obtain ⟨k,hk'⟩ := h K hk
  obtain ⟨C,hC,hc⟩ := hk' a ha
  have hF := Radius.finalCost_nn f p.pos (base_nn p μ)
  obtain ⟨j,hj,hj',hs⟩ := strength (div_nonneg hC hu.1.le) hF
  obtain ⟨m,hm⟩ := large_errors hk hb hδ (mul_nonneg hj.le hF)
  obtain ⟨R₀,hR⟩ := radius p (half_pos hj)
  refine ⟨p,f,j,b/2,i+k+m+3,R₀,hδ,hj,half_pos hb,by omega,hR,?_,?_⟩
  · intro L H N _ _ hL hK hN
    exact ⟨(hm L H (by omega) hK).2,fun t => (hc L H N (by omega) hK hN μ hu t).1⟩
  · intro L H N _ _ hL hK hN t W hw
    obtain ⟨he,hn⟩ := hm L H (by omega) hK
    obtain ⟨hf,hr⟩ := hc L H N (by omega) hK hN μ hu t
    exact ⟨a,_,⟨local_parent p hN t μ,hw.2,hf.self,hw.self,base_nn p μ,hj.le,hj'⟩,
      hf,hi L H N (by omega) hK hN t,(attenuation_pos ..).le,by unfold width; linarith only [hn,hδ],he,
      C/μ,2048*2051,hs,hr⟩

namespace FixedData
variable (P : FixedData K μ δ)

def Tolerance (r ε : ℝ) : Prop := ∀ L H [NeZero L] [NeZero H] (W : Op (Orb (Cell L H))),
  BallPerturbation r ε W → PathLocal P.p.pos (P.j/2) W

theorem tolerance (hr : 0 ≤ r) : ∃ ε > 0, P.Tolerance r ε :=
  BallPerturbation.threshold P.p.pos (half_pos P.threshold) hr

omit [NeZero L] [NeZero H] in
theorem large (hm : P.m₀ ≤ min L H) (hn : L*H = 2*N) : 3 ≤ N := by
  obtain ⟨hL,hH⟩ := le_min_iff.mp (P.size.trans hm)
  have := Nat.mul_le_mul hL hH
  omega

theorem guide (hm : P.m₀ ≤ min L H) (hk : (max L H:ℕ) ≤ K*(min L H:ℕ))
    (hn : L*H = 2*N) (t : Twist) (hR : P.R₀ ≤ R) (hw : PathLocal P.p.pos (P.j/2) W) :
    ∃ a ε, Guided P.f P.p.pos N t (base P.p μ) P.j a ε (width P.b L H)
      (boundedOp (hard L H t μ N))
      (boundedOp (Short.truncated L H R t μ N - hard L H t μ N + W)) := by
  have hh := (truncate P.p L H N R t μ).add hw
  exact P.stable hm hk hn t _ ⟨hh.1,hh.2.mono (by linarith only [P.radius R hR])⟩

theorem island (ht : P.Tolerance r ε) (hm : P.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ K*(min L H:ℕ)) (hn : L*H = 2*N)
    (t : Twist) (hR : P.R₀ ≤ R)
    (hw : BallPerturbation r ε W) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Island N (width P.b L H) δ (Short.path L H R t μ N W s) := by
  obtain ⟨a,ε,hg⟩ := P.guide hm hk hn t hR (ht L H W hw)
  exact (hg.island hs).relax le_rfl (by linarith [hg.small,P.gap])

end FixedData

end FCI.Bose.Spin
