module

public import FCI.PatchInside
public import FCI.DetectorLift

/-!
# A linear increase of the tail scale absorbs the polynomial sensor cost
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

theorem buffer (h : SqrtTail x 0 P.ν a M X) (hr : a ≤ R)
    (hv : ‖X‖ ≤ 1) (hm : M*attenuation P.ν (R-a) ≤ 1) :
    SqrtTail x 0 P.ν R 1 X := by
  refine ⟨h.pos,h.one.trans hr,hv,fun w hw => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx w (hr.trans hw)
  refine ⟨Y,hy,he.trans ?_⟩
  rw [show w-a = R-a+(w-R) by ring,attenuation_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (attenuation_pos ..).le

def Stretches (P : LocalRates) (a : ℝ) :=
  1 ≤ a ∧ ∀ z ≥ (1:ℝ), z+P.shift ≤ a*z ∧
    P.sensorCost*z^4*12 * attenuation P.ν (a*z-(z+P.shift)) ≤ 1

theorem stretch (P : LocalRates) : ∃ a, Stretches P a := by
  obtain ⟨s,hs⟩ := Filter.eventually_atTop.mp (Mesh.poly_exp (P.sensorCost*12) 4 P.decay)
  let u := max s 1
  have hu : 1 ≤ u := le_max_right ..
  let a := 1+P.shift+u
  refine ⟨a,by unfold a; linarith [P.shift_pos],fun z hz => ?_⟩
  let R := a*z-(z+P.shift)
  have hr : u*z ≤ R := by
    unfold R a
    linarith only [le_mul_of_one_le_right P.shift_pos.le hz]
  have hz' : z ≤ R := (le_mul_of_one_le_left (by linarith) hu).trans hr
  have he := hs R ((le_max_left ..).trans ((le_mul_of_one_le_right
    (zero_le_one.trans hu) hz).trans hr))
  refine ⟨sub_nonneg.mp ((zero_le_one.trans hz).trans hz'),?_⟩
  rw [attenuation,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hz) hz' 4)
    (show 0 ≤ P.sensorCost*12 from mul_nonneg P.sensorCost_pos.le (by norm_num))
  exact le_trans (le_of_eq (by ring)) (hh.trans he)

theorem sensor_size (h : SignalData P b t J P.ν m) (hz : 1 ≤ z) (hm : z^2 ≤ m)
    (hx : LocalTest x z X) : ‖sensor b (ground D D t J) X‖ ≤ 48 := by
  have hc := (h.distinguish.correction (attenuation_pos ..).le le_rfl
    h.pos hz hm hx.supp hx.norm).norm
  have he : ‖mean3 (ground D D t J) X • (1:EndC D D)‖ ≤ 12 := by
    rw [norm_smul]
    have hi : ‖(1:EndC D D)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans
      ((mean3_bound (ground_three h.physical _) _).trans hx.norm)
  unfold sensor
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((h.localMix.mix.gap.terminal_bound X).trans hx.norm) he)) hc).trans ?_)
  norm_num

end FCI.Box.Patch
