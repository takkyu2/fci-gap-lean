module

public import FCI.Transient

/-!
# Cooling of observables with a square-root exponential tail
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling Screen Fock

def transientCost (r D C : ℝ) := 2 + 2*(2*edgeFactor r + mixCost r D C)*mixScale

theorem transientCost_pos {r D C : ℝ} (hc : 0 ≤ C) : 0 < transientCost r D C := by
  have he := edgeFactor_nn r
  have hm := mixCost_nn r D hc
  have hs := mixScale_pos
  unfold transientCost
  positivity

namespace MixingData
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {u : Cell L H} {X : EndC L H} {r D C l ν M t : ℝ}

theorem transient_norm (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) :
    ‖p.transient t X‖ ≤ transientCost r D C * l^4 * M * attenuation ν t := by
  have hl := hx.one
  obtain ⟨Y,hy,hn,he⟩ := hx.bounded (show l ≤ l+t by linarith)
  rw [add_sub_cancel_left] at he
  have hp : 1 ≤ (l+t)^2 := one_le_pow₀ (by linarith)
  have hh := h.mix _ _ hp _ hy t ht
  change ‖p.transient t Y‖ ≤ _ at hh
  have hs := mul_le_mul hn (stretch_time hv hl ht)
    (mul_nonneg (sq_nonneg _) (timeFactor_pos _).le) (mul_nonneg (by norm_num) hx.nn)
  have hm := mixCost_nn r D h.rate.nn
  have hi := mul_le_mul_of_nonneg_left hs hm
  have ha := mul_nonneg hx.nn (attenuation_pos ν t).le
  have hk := mul_nonneg (mul_nonneg (edgeFactor_nn r) mixScale_pos.le)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hl) 4) ha)
  unfold transientCost
  linarith only [hk,hi,hh,he,le_mul_of_one_le_left ha (one_le_pow₀ (n := 4) hl),
    h.gap.transient_change ht X Y,norm_le_norm_sub_add (p.transient t X) (p.transient t Y)]

theorem transient_space (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) {z : ℝ} (hz : l+shiftRadius r D+t ≤ z) :
    ∃ Y : EndC L H, Supported (sites (inside u (z^2))) 0 Y ∧
      ‖p.transient t X - Y‖ ≤ transientCost r D C * M * attenuation ν (z-shiftRadius r D-l) := by
  have hl := hx.one
  have hh := shiftRadius_ge h.pos h.nn
  have hh' : l+shiftRadius r D ≤ z := by linarith
  obtain ⟨Y,hy,hn,he⟩ := hx.bounded (show l ≤ z-shiftRadius r D by linarith)
  have hp : 1 ≤ (z-shiftRadius r D)^2 := one_le_pow₀ (by linarith)
  obtain ⟨Z,hz,ha⟩ := h.duration hp hy ht (show t ≤ z by linarith)
  refine ⟨Z,hz.mono (sites_mono (inside_mono (window_square h.pos h.nn hl hh') u)),?_⟩
  have hs := mul_le_mul hn (stretch_space hx.pos hv h.pos h.nn hl hh')
    (mul_nonneg (sq_nonneg _) (timeFactor_pos _).le) (mul_nonneg (by norm_num) hx.nn)
  have hk := mul_le_mul_of_nonneg_left hs (add_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (edgeFactor_nn r)) (mixCost_nn r D h.rate.nn))
  unfold transientCost
  linarith only [he,hk,ha,h.gap.transient_change ht X Y,
    norm_sub_le_norm_sub_add_norm_sub (p.transient t X) (p.transient t Y) Z]

theorem transient_tail (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) :
    SqrtTail u 0 ν (l+shiftRadius r D+t) (transientCost r D C * l^4 * M * attenuation ν t)
      (p.transient t X) := by
  refine ⟨hx.pos,by linarith [hx.one,shiftRadius_ge h.pos h.nn],h.transient_norm hv hx ht,
    fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.transient_space hv hx ht hz
  refine ⟨Y,hy,he.trans ?_⟩
  rw [mul_assoc _ (attenuation ν t),← attenuation_add,
    show t+(z-(l+shiftRadius r D+t)) = z-shiftRadius r D-l by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (transientCost_pos h.rate.nn).le (one_le_pow₀ hx.one)) hx.nn)
    (attenuation_pos ..).le

end MixingData
end FCI.Box
