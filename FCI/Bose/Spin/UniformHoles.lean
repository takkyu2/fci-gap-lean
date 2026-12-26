module

public import FCI.Bose.Spin.Counting
public import FCI.Bose.Spin.Cooled

/-!
# A uniform hole test on every physical sector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen

section
theorem uniform_signals {K : ℝ} (hk : 1 ≤ K) :
    ∃ m₀ : ℕ, ∀ ν ∈ Set.Ioc (0:ℝ) (1/3200), ∀ (q : ℕ) (B : ℝ), 0 ≤ B →
      ∃ Z ≥ (0:ℝ), ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
      (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
      ∀ t : Twist, DemandBound L H N t ν q B → HoleTest L H N t (q+4) Z := by
  obtain ⟨_,_,_,_,_,_,m₁,h₁⟩ := uniform_cooling
  let P := Relax.rates
  obtain ⟨ρ,hr,a,ha,m₂,h₂⟩ := uniform_blind K
  obtain ⟨m₃,h₃⟩ := exists_nat_gt (4*K/a^2)
  let F := K^2/ρ^2
  have hf : 0 ≤ F := by unfold F; positivity
  refine ⟨max m₁ (max m₂ m₃),fun ν hν q B hb => ⟨_,P.zCost_nn q hb hf,?_⟩⟩
  intro L H N _ _ hm hK hM t hd
  have hL : (L:ℝ) ≤ K*(min L H:ℕ) := le_trans (Nat.cast_le.mpr (le_max_left ..)) hK
  have hH : (H:ℝ) ≤ K*(min L H:ℕ) := le_trans (Nat.cast_le.mpr (le_max_right ..)) hK
  obtain ⟨p,hp,hc⟩ := h₁ L H N ((le_min_iff.mp (le_of_max_le_left hm)).1)
    ((le_min_iff.mp (le_of_max_le_left hm)).2) hM t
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
    refine ⟨hM,hp,hc.twist,fun x A hx hs v hv => (hdist x A hx hs v hv).trans ?_,hν.1,hν.2⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (sq_nonneg _)
  refine b.hole_test hb hf (by positivity) ?_ hd
  refine (mul_le_mul hL hH (by positivity) (by positivity)).trans_eq ?_
  unfold F
  field_simp
end

theorem uniform_holes {K : ℝ} (hk : 1 ≤ K) {q : ℕ} (hq : 2048*2051 ≤ q) :
    ∃ Z ≥ (0:ℝ), ∃ m : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
      ∀ t, HoleTest L H N t (q+8) Z := by
  obtain ⟨m₁,h₁⟩ := uniform_signals hk
  obtain ⟨B,hB,m₂,h₂⟩ := uniform_counting hk Relax.rates.decay
    (by omega : 2048*2051 ≤ q+4)
  obtain ⟨Z,hZ,h⟩ := h₁ _ ⟨Relax.rates.decay,Relax.rates.time⟩ (q+4) B hB
  exact ⟨Z,hZ,max m₁ m₂,fun L H N _ _ hm hK hN t => h L H N (le_of_max_le_left hm)
    hK hN t (h₂ L H N (le_of_max_le_right hm) hK hN t)⟩

end FCI.Bose.Spin
