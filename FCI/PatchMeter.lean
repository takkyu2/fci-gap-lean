module

public import FCI.PatchScale

/-!
# Calibrated readings with a unit tail bound and exact evaluation on holes
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Pulse (Space D D)} {P : LocalRates} {m z a M R δ : ℝ}
    {x : Cell D D} {X : EndC D D}

def meter (b : Pulse (Space D D)) (t : Twist) (J : ℕ) (X : EndC D D) :=
  (Complex.ofReal (48:ℝ)⁻¹) • sensor b (ground D D t J) X

theorem meter_tail (h : SignalData P b t J P.ν m) (ha : Stretches P a)
    (hz : 1 ≤ z) (hm : z^2 ≤ m) (hx : LocalTest x z X) :
    SqrtTail x 0 P.ν (a*z) 1 (meter b t J X) := by
  have hu := h.tail hz hm hx.supp hx.norm
  have ht := hu.smul (Complex.ofReal (48:ℝ)⁻¹)
  have he := ha.2 z hz
  apply buffer ht he.1
  · rw [norm_smul]
    norm_num
    linarith only [sensor_size h hz hm hx]
  · have hk : ‖(Complex.ofReal (48:ℝ)⁻¹)‖ ≤ 1 := by norm_num
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hu.nn (attenuation_pos ..).le) hk).trans he.2

theorem meter_kills (h : SignalData P b t J P.ν m) (hx : LocalTest x z X) :
    Kills (ground D D t J) (meter b t J X) :=
  (sensor_kills h.relax.choose_spec h.localMix.mix.gap hx.supp.conserves J).smul _

theorem meter_value (h : SignalData P b t J P.ν m) (hx : LocalTest x z X)
    {v : Space D D} (hn : n < J) (hv : v ∈ ground D D t n) :
    deviation (ground D D t J) v X = 48 * Cooling.val (meter b t J X) v := by
  unfold meter
  rw [val_smul,sensor_value h.relax.choose_spec h.localMix.mix.gap hx.supp.conserves hn hv]
  ring

theorem meter_small (h : SignalData P b t J P.ν m) (hx : LocalTest x z X)
    (hm : z^2 ≤ m) {v : Space D D} (hv : v ∈ ground D D t J) :
    |deviation (ground D D t J) v X| ≤ attenuation P.ν (√(2*(D+(D:ℝ))))*12*‖v‖^2 :=
  (h.distinguish x X (hx.supp.mono (sites_mono (inside_mono hm x))) hx.symm v hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.norm (attenuation_pos ..).le)
      (sq_nonneg _))

end FCI.Box.Patch
