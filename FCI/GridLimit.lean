module

public import FCI.GridFit

/-!
# Large patches at fixed aspect ratio
-/

@[expose] public section
noncomputable section
open Filter Real
namespace FCI.Box.Mesh

variable {P : LocalRates} {r C c m U J a : ℝ}

theorem fit (P : LocalRates) (U : ℝ) (hj : 0 ≤ J) (ha : 0 < a) :
    ∀ᶠ m : ℝ in atTop, ∀ L H N : ℕ, L*H = 3*N → (L:ℝ) ≤ U*m → (H:ℝ) ≤ U*m →
      stepSize L H N (gridEntry J L H (grid a m)) ≤ 1/4 ∧
      gridCost P m L H N (grid a m) J (exp (-(4*a)*m)) ≤ exp (-a*m) := by
  let B := displacement U J
  let D := probeCost U P
  have hD : 0 ≤ D := by have := P.weight; unfold D probeCost; positivity
  filter_upwards [poly_exp (4*B) 7 (show 0 < 2*a by positivity),
    poly_exp (800000*D) 3 ha,poly_exp (960000*B^2) 14 ha,eventually_ge_atTop (1:ℝ)]
    with m h₁ h₂ h₃ hm L H N h hl hh
  obtain ⟨hk,hk',hk''⟩ := grid_bounds ha (zero_lt_one.trans_le hm)
  have hd := travel_growth P hm (exp_pos (-(4*a)*m)).le hl hh
  have hb := step_growth h hm hj hl hh (lt_of_lt_of_le (by decide : 0 < 2) hk)
  have hn : 0 ≤ stepSize L H N (gridEntry J L H (grid a m)) := by
    have := boostBound_nn
    have := orbitals_nn L H
    unfold stepSize firstCost gridEntry
    positivity
  exact balance hk' hk'' hd hb hn hD (zero_le_one.trans hm) h₁ h₂ h₃

def Interior (P : LocalRates) (U a m : ℝ) :=
  ∀ (L H N : ℕ) [NeZero L] [NeZero H], L*H = 3*N →
    30*(P.reach*m) ≤ L → 30*(P.reach*m) ≤ H → (L:ℝ) ≤ U*m → (H:ℝ) ≤ U*m →
    ∀ (t : Twist) (x : Cell L H) (A : EndC L H),
      Test x m A → Clear x (P.reach*m+m+m) →
      ∀ v ∈ ground L H t N, |deviation (ground L H t N) v A| ≤ exp (-a*m)*‖v‖^2

theorem interior (U : ℝ) :
    ∃ P : LocalRates, ∃ a > 0, ∀ᶠ m : ℝ in atTop, Interior P (U*P.reach) a m := by
  obtain ⟨P,r,hr,C,_,c,m₀,hs⟩ := shields
  obtain ⟨J,hJ,hj⟩ := unit_jets
  obtain ⟨a,ha,he⟩ := precision P hr C
  refine ⟨P,a,ha,?_⟩
  filter_upwards [he,fit P (U*P.reach) hJ ha,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (m₀:ℝ)] with m hε hf hm hm₀
  intro L H N hL hH heq hl hh hL' hH' t x A ht hx v hv
  have hk := (grid_bounds ha (zero_lt_one.trans_le hm)).1
  have hq : (m₀:ℝ) ≤ 30*(P.reach*m) := by
    linarith only [hm₀,hm,le_mul_of_one_le_left (zero_le_one.trans hm) P.reach_ge]
  have bs := hs L H (Nat.cast_le.mp (hq.trans hl)) (Nat.cast_le.mp (hq.trans hh))
  obtain ⟨hb,hd⟩ := hf L H N heq hL' hH'
  let _ : NeZero (grid a m) := ⟨by omega⟩
  exact (patch heq hj hJ bs ht hx hl hh hε hk hb hv).trans
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

end FCI.Box.Mesh
