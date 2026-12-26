module

public import FCI.PatchCount

/-!
# Terminal readings outside an implanted patch are exponentially small
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D J : ℕ} [NeZero D] {g : Cell L H ↪ Cell D D}
    {t : Twist} {v : Space L H} {w : Space D D} {b : Pulse (Space D D)}
    {P : LocalRates} {l R μ c C : ℝ} {A : EndC D D} {x : Cell D D}

theorem terminal_square (h : LocalCooling P b) (ha : SqrtTail x 0 P.ν l 1 A) :
    SqrtTail x 0 P.ν (l+P.shift) (3*P.sensorCost*l^4) (b.terminal (star A*A)) := by
  have ht := h.mix.transient_tail P.time ha.square (le_refl 0)
  rw [add_zero,attenuation,mul_zero,exp_zero,mul_one] at ht
  have hh := (ha.square.mono (le_add_of_nonneg_right P.shift_pos.le) le_rfl).sub ht
  rw [Pulse.transient,Pulse.initial,one_apply_eq_self,sub_sub_cancel] at hh
  refine hh.mono le_rfl ?_
  unfold LocalRates.sensorCost
  linarith only [one_le_pow₀ ha.one (n := 4)]

def guardLoss (P : LocalRates) (R : ℝ) := 6*P.sensorCost*R^4*attenuation P.ν (R/2)

theorem exterior (a : Fibres (orb g)) (h : LocalCooling P b) (hb : Cooled b t J μ c C)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hg : w ∈ ground D D t J)
    (ha : SqrtTail x 0 P.ν l 1 A) (hk : Kills (ground D D t J) A)
    (hr : l+P.shift ≤ R/2)
    (hd : ∀ i, R^2 < sep x (g i)) :
    finalValue (a.replace v w) b (star A*A) ≤ guardLoss P R := by
  have hh : 1 ≤ l := ha.one
  have hl : 0 ≤ l := zero_le_one.trans hh
  have hr' : l+P.shift ≤ R := by linarith [P.shift_pos]
  obtain ⟨Y,hy,he⟩ := (terminal_square h ha).approx R hr'
  have hs : Disjoint (sites (inside x (R^2))) (univ.map (orb g)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_map.mp hj
    exact (hd u).not_ge (mem_filter.mp (mem_product.mp hi).1).2
  let q := changeOf a hv hw
  have hf := (le_abs_self _).trans (q.bound (b.terminal (star A*A) - Y))
  rw [map_sub,q.away hy hs,sub_zero] at hf
  have ho : b.terminal (star A*A) w = 0 := hb.gap.terminal_kill (hb.dark w hg)
    (by rw [mul_apply_eq_comp,hk w hg,map_zero])
  have hi : q.φ (b.terminal (star A*A)) = finalValue (a.replace v w) b (star A*A) := by
    rw [change_value,show Cooling.val (b.terminal (star A*A)) w = 0 by
      rw [Cooling.val,ho,inner_zero_right,Complex.zero_re],sub_zero]
    exact sum_congr rfl fun _ _ => hb.gap.terminal_val _ _
  rw [hi] at hf
  have hu := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  refine hf.trans (hu.trans ?_)
  rw [guardLoss,← mul_assoc,← mul_assoc,show 2*(3*P.sensorCost) = 6*P.sensorCost by ring]
  have hs' := P.sensorCost_pos
  exact mul_le_mul (by gcongr; linarith [P.shift_pos])
    (attenuation_mono P.decay.le (by linarith)) (attenuation_pos ..).le (by positivity)

end FCI.Box.Patch
