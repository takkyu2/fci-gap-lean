module

public import FCI.DemandBound
public import FCI.UniformLocal

/-!
# Uniform passage from detector counting to relative bounds and physical gaps
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

theorem uniform_signals {K : ℝ} (hk : 1 ≤ K) :
    ∃ m₀ : ℕ, ∀ ν ∈ Set.Ioc (0:ℝ) (1/3200), ∀ (q : ℕ) (B : ℝ), 0 ≤ B →
      ∃ Z ≥ (0:ℝ), ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
      (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
      ∀ t : Twist, DemandBound L H N t ν q B → HoleTest L H N t (q+4) Z := by
  obtain ⟨P,c,m₁,h₁⟩ := kernel_cooling
  obtain ⟨ρ,hr,a,ha,m₂,h₂⟩ := uniform_blind K
  obtain ⟨m₃,h₃⟩ := exists_nat_gt (4*K/a^2)
  let F := K^2/ρ^2
  have hf : 0 ≤ F := by unfold F; positivity
  refine ⟨max m₁ (max m₂ m₃),fun ν hν q B hb => ⟨_,P.zCost_nn q hb hf,?_⟩⟩
  intro L H N _ _ hm hK hM t hd
  have hL : (L:ℝ) ≤ K*(min L H:ℕ) := le_trans (Nat.cast_le.mpr (le_max_left ..)) hK
  have hH : (H:ℝ) ≤ K*(min L H:ℕ) := le_trans (Nat.cast_le.mpr (le_max_right ..)) hK
  obtain ⟨p,hp,hc⟩ := h₁ L H ((le_min_iff.mp (le_of_max_le_left hm)).1)
    ((le_min_iff.mp (le_of_max_le_left hm)).2) t
  obtain ⟨h₂',h₃'⟩ := max_le_iff.mp (le_of_max_le_right hm)
  have hh : 4*K ≤ ((min L H:ℕ):ℝ)*a^2 :=
    (div_le_iff₀ (by positivity)).mp (h₃.le.trans (Nat.cast_le.mpr h₃'))
  have he : √(2*(L+(H:ℝ))) ≤ a*(min L H:ℕ) := by
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    linarith only [hL,hH,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ ((min L H:ℕ):ℝ) by positivity)]
  have hu : exp (-a*(min L H:ℕ)) ≤ attenuation ν (√(2*(L+(H:ℝ)))) := by
    apply exp_le_exp.mpr
    rw [neg_mul,neg_mul]
    exact neg_le_neg ((mul_le_of_le_one_left (sqrt_nonneg _) (by linarith [hν.2])).trans he)
  have hdist := h₂ L H N h₂' hK hM t
  have b : SignalData P p t N ν (ρ*(min L H:ℕ)) := by
    refine ⟨hM,hp,⟨c,hc⟩,fun x A hx hs v hv => (hdist x A hx hs v hv).trans ?_,hν.1,hν.2⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (sq_nonneg _)
  refine b.hole_test hb hf (by positivity) ?_ hd
  refine (mul_le_mul hL hH (by positivity) (by positivity)).trans_eq ?_
  unfold F
  field_simp

theorem gap_of_counting {K : ℝ} (hk : 1 ≤ K) :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m₀ : ℕ,
    ∀ ν ∈ Set.Ioc (0:ℝ) (1/3200), ∀ r > 0, ∀ q ≥ 10, ∀ B ≥ (0:ℝ), ∃ j > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ t : Twist, DemandBound L H N t ν (q+4) B →
    ∀ μ ∈ Set.Ioc 0 μ₀, ∀ (l M : ℝ) (Y : Cell L H → EndC L H),
    M*l^(q+8) ≤ μ*j → Tests (ground L H t N) r l M Y →
    Anchored t N (μ*d) (displaced t μ N Y) := by
  obtain ⟨m₁,h₁⟩ := uniform_signals hk
  obtain ⟨μ₀,d,hμ,hd,m₂,h₂⟩ := uniform_local_gap
  refine ⟨μ₀,d,hμ,hd,max m₁ m₂,fun ν hv r hr q hq B hb => ?_⟩
  obtain ⟨Z,hz,h⟩ := h₁ ν hv (q+4) B hb
  obtain ⟨j,hj,he⟩ := h₂ r hr q hq Z hz
  refine ⟨j,hj,?_⟩
  intro L H N _ _ hm hK hM t hD μ hu l M Y hs ht
  obtain ⟨hl,hh⟩ := le_min_iff.mp (le_of_max_le_right hm)
  exact he L H N hl hh hM t μ hu l M Y hs
    (Or.inr ⟨h L H N (le_of_max_le_left hm) hK hM t hD,ht⟩)

end FCI.Box
