module

public import FCI.CoolingWindow

/-!
# One step of local convergence

This comparison needs locality at the two endpoints only. The time
derivative of a local observable does not need to be truncated.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
  {C r D t m s : ℝ} {u : Cell L H} {X : EndC L H}

structure MixingData (p : Pulse (Space L H)) (r D C : ℝ) : Prop where
  pos : 0 < r
  nn : 0 ≤ D
  gap : Pulse.Gapped p (1/200) (1/400)
  rate : RateBound p C
  light : LightCone p r D

def stepCost (r D C : ℝ) := 6*edgeFactor r + 4 + 1600*C*areaFactor r D

theorem stepCost_nn (r D : ℝ) (hc : 0 ≤ C) : 0 ≤ stepCost r D C := by
  have := edgeFactor_nn r
  have := areaFactor_nn r D
  unfold stepCost
  positivity

namespace MixingData
variable (h : MixingData p r D C)
include h

theorem near (hm : 1 ≤ m) (hx : Supported (sites (inside u m)) 0 X)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ t+1) :
    ∃ Y : EndC L H, Supported (sites (inside u (window r D m t))) 0 Y ∧
      ‖p.run s X - Y‖ ≤ ‖X‖ * (edgeFactor r * m^2 * timeFactor t) := by
  obtain ⟨Y,hy,_,he⟩ := h.light u m hm X hx _ (window_ge h.pos h.nn ht m) s hs
  exact ⟨Y,hy,he.trans (mul_le_mul_of_nonneg_left (window_cone h.pos h.nn ht hs' m)
    (norm_nonneg _))⟩

theorem step (hm : 1 ≤ m) (hx : Supported (sites (inside u m)) 0 X)
    (ht : 0 ≤ t) (hs : t ≤ s) (hs' : s ≤ t+1) :
    ‖p.run s X - p.run t X‖ ≤ stepCost r D C * m^2 * ‖X‖ * timeFactor t := by
  obtain ⟨Y,hy,he⟩ := h.near hm hx ht (ht.trans hs) hs'
  obtain ⟨Z,hz,hf⟩ := h.near hm hx ht ht (by linarith)
  have hj := h.rate.difference h.gap ht hs (Complex.I • X)
  rw [map_smul,map_smul,← smul_sub,norm_smul,Complex.norm_I,one_mul] at hj
  have c := h.rate.nn
  have hi := (h.rate.difference h.gap ht hs X).local_norm hj
    (by positivity) (by positivity) (hy.sub hz)
  have hd := (norm_sub_le (p.run s X - Y) (p.run t X - Z)).trans (add_le_add he hf)
  rw [show p.run s X - Y - (p.run t X - Z) = p.run s X - p.run t X - (Y-Z) by abel] at hd
  have hk := mul_le_mul_of_nonneg_left (window_cost h.pos h.nn hm ht u)
    (mul_nonneg (norm_nonneg X) c)
  have hl : exp (-((1/400)/2*t)) ≤ m^2 * timeFactor t := by
    refine le_trans ?_ (le_mul_of_one_le_left (timeFactor_pos _).le (one_le_pow₀ hm))
    rw [timeFactor,exp_le_exp]
    linarith
  unfold stepCost
  linarith only [hi,hd,hk,mul_le_mul_of_nonneg_left hl (norm_nonneg X)]

end MixingData
end FCI.Box
