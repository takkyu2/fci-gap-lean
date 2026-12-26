module

public import FCI.Bose.Spin.Deviation
public import FCI.Bose.Spin.Readout
public import FCI.Bose.Spin.Indicators
public import FCI.DetectorLift

/-!
# Detecting a missing boson using cooled local observations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Bridge

section
variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Station L H} {A : EndC L H} {v : Space L H} {a c γ : ℝ}

def sensor (p : Station L H) (V : Submodule ℂ (Space L H)) (A : EndC L H) :=
  p.terminal A - mean2 V A • (1:EndC L H) - centeredPart V A

theorem sensor_self (p : Station L H) (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (sensor p V A) = sensor p V A := by
  rw [sensor,star_sub (p.terminal A - mean2 V A • (1:EndC L H)) (centeredPart V A),
    star_sub (p.terminal A) (mean2 V A • (1:EndC L H)),p.terminal_star,star_smul,star_one,
    centered_self ha,mean2_self ha,ha]
end

section
variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist} {p : Station L H}
    {A : EndC L H} {v : Space L H}
theorem sensor_kills (hr : p.t = t)
    (ha : Conserves A.toLinearMap) (N : ℕ) :
    Kills (ground L H t N) (sensor p (ground L H t N) A) := by
  intro v hv
  simp only [sensor,sub_apply,terminal_project hr ha hv,centeredPart,mul_apply_eq_comp,
    smul_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr hv,sub_self]

theorem sensor_lower (hr : p.t = t)
    (ha : Conserves A.toLinearMap) (hn : n < N) (hv : v ∈ ground L H t n) :
    sensor p (ground L H t N) A v =
      (ground L H t n).starProjection (A v) - mean2 (ground L H t N) A • v := by
  simp only [sensor,sub_apply,terminal_project hr ha hv,centeredPart,mul_apply_eq_comp,
    smul_apply,one_apply_eq_self,projection_miss hn hv,map_zero,smul_zero,sub_zero]

theorem sensor_preserves (hr : p.t = t)
    (ha : Conserves A.toLinearMap) (hn : n < N) :
    Preserves (ground L H t N) (ground L H t n) (sensor p (ground L H t N) A) := by
  refine ⟨sensor_kills hr ha N,fun v hv => ?_⟩
  rw [sensor_lower hr ha hn hv]
  exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (Submodule.smul_mem _ _ hv)

theorem sensor_value (hr : p.t = t)
    (ha : Conserves A.toLinearMap) (hn : n < N) (hv : v ∈ ground L H t n) :
    Cooling.val (sensor p (ground L H t N) A) v = Net.offsetMean (ground L H t N) v A := by
  rw [Cooling.val,sensor_lower hr ha hn hv,inner_sub_right,inner_smul_right,
    ← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_eq_complex_ofReal,Complex.sub_re,mul_comm (mean2 ..),
    Complex.re_ofReal_mul,mean2_re]
  rw [Net.offsetMean,sub_apply,smul_apply,smul_eq_mul]
  rfl
end

section
variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist} {p : Station L H}
  {A : EndC L H} {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}
structure SignalData (P : LocalRates) (p : Station L H) (t : Twist) (N : ℕ)
    (ν m : ℝ) : Prop where
  physical : L*H = 2*N
  localMix : LocalCooling P p
  twist : p.t = t
  distinguish : Blind (ground L H t N) m (attenuation ν (√(2*(L+(H:ℝ)))))
  pos : 0 < ν
  time : ν ≤ 1/3200

theorem SignalData.tail (b : SignalData P p t N ν m)
    (hl : 1 ≤ l) (hm : l^2 ≤ m) (ha : Supported (sites (inside x (l^2))) 0 A) (hM : ‖A‖ ≤ M) :
    SqrtTail x 0 ν (l+P.shift) (P.sensorCost*l^4*M) (sensor p (ground L H t N) A) := by
  have h := SqrtTail.of_support b.pos hl ha hM
  have ht := b.localMix.mix.transient_tail b.time h.encode (le_refl 0)
  rw [add_zero,attenuation,mul_zero,exp_zero,mul_one] at ht
  have ht' := read_tail ht
  rw [Pulse.transient,Pulse.initial,one_apply_eq_self,map_sub,read_encode] at ht'
  change SqrtTail x 0 ν (l+P.shift) _ (A - p.terminal A) at ht'
  have hf := le_add_of_nonneg_right (a := l) P.shift_pos.le
  have hy := (h.mono hf le_rfl).sub ht'
  rw [sub_sub_cancel] at hy
  have hi : SqrtTail x 0 ν l 1 (1:EndC L H) :=
    .of_support b.pos hl (.one _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_apply_eq_self,one_mul])
  have hg := (hi.smul (mean2 (ground L H t N) A)).mono hf
    (show _ ≤ M by rw [mul_one]; exact (mean2_bound (Bose.ground_two b.physical _) _).trans hM)
  have hh := b.distinguish.correction (attenuation_pos ..).le le_rfl b.pos hl hm ha hM
  have hd := (norm_nonneg _).trans hM
  apply ((hy.sub hg).sub (hh.mono hf le_rfl)).mono le_rfl
  unfold LocalRates.sensorCost
  linarith only [le_mul_of_one_le_left hd (one_le_pow₀ hl (n := 4))]

theorem SignalData.test (b : SignalData P p t N ν m) (hn : n < N)
    (hl : 1 ≤ l) (hm : l^2 ≤ m) (ha : Supported (sites (inside x (l^2))) 0 A)
    (hs : star A = A) (hM : ‖A‖ ≤ M) :
    Detector (ground L H t N) (ground L H t n) x ν (l+P.shift) (P.sensorCost*l^4*M)
      (sensor p (ground L H t N) A) :=
  ⟨sensor_preserves b.twist ha.conserves hn,
    sensor_self p hs _,b.tail hl hm ha hM⟩
end

end FCI.Bose.Spin
