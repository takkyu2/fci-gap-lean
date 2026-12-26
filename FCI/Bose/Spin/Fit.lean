module

public import FCI.Bose.Spin.Growth

/-!
# Choosing the twist mesh as a function of the probing radius
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box
open Box.Mesh (stepSize firstCost grid balance grid_bounds poly_exp)
open Flow.Resolution

namespace Bounds
variable {U J δ : ℝ} (p : Bounds)

theorem fit (U : ℝ) (hj : 0 ≤ J) (hd : 0 < δ) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop, 4 ≤ grid a m ∧
      ∀ L H N : ℕ, L*H = 2*N → (L:ℝ) ≤ U*m → (H:ℝ) ≤ U*m →
        stepSize L H N (entryCost J L H (grid a m)) ≤ 1/4 ∧
        p.loss L H N (grid a m) δ m J ≤ exp (-a*m) := by
  let B := dilation U J
  let D := p.overhead U δ
  have hD : 0 ≤ D := by
    have := p.nonneg
    have := p.nn
    have := duration_pos hd
    unfold D overhead
    positivity
  let a := p.rate/4
  have ha : 0 < a := div_pos p.rate_pos (by norm_num)
  refine ⟨a,ha,?_⟩
  filter_upwards [poly_exp (4*B) 7 (show 0 < 2*a by positivity),
    poly_exp (800000*D) 7 ha,poly_exp (960000*B^2) 14 ha,eventually_ge_atTop (1:ℝ),
    poly_exp 4 0 (show 0 < 2*a by positivity)] with m h₁ h₂ h₃ hm h₄
  obtain ⟨hk,hk',hk''⟩ := grid_bounds ha (zero_lt_one.trans_le hm)
  rw [pow_zero,mul_one] at h₄
  refine ⟨by exact_mod_cast h₄.trans hk',fun L H N h hl hh => ?_⟩
  have ht := p.drift_growth h hm hd hl hh
  have hb := step_growth h hm hj hl hh (lt_of_lt_of_le (by decide : 0 < 2) hk)
  have hn : 0 ≤ stepSize L H N (entryCost J L H (grid a m)) := by
    have := orbitals_nn L H
    unfold stepSize firstCost entryCost
    positivity
  refine balance (D := D*m^4) hk' hk'' (ht.trans_eq ?_) hb hn (by positivity)
    (zero_le_one.trans hm) h₁ (le_trans (le_of_eq ?_) h₂) h₃
  · rw [noise,show 4*a = p.rate by unfold a; ring]
    unfold D
    ring
  · ring

end Bounds

end FCI.Bose.Spin
