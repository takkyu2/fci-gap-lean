module

public import FCI.CooledSignal
public import FCI.SmallGlobal

/-!
# Local detection of deviations from the triplet by the cooled observable
-/

@[expose] public section
noncomputable section
open Finset Real Module
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}

def LocalRates.sensorCost (P : LocalRates) := 4 + transientCost P.r₀ P.D P.C

theorem LocalRates.sensorCost_pos (P : LocalRates) : 0 < P.sensorCost :=
  add_pos (by norm_num) (transientCost_pos P.ceiling)

structure SignalData (P : LocalRates) (p : Pulse (Space L H)) (t : Twist) (N : ℕ)
    (ν m : ℝ) : Prop where
  physical : L*H = 3*N
  localMix : LocalCooling P p
  relax : ∃ c, Relaxation p t (1/400) c
  distinguish : Blind (ground L H t N) m (attenuation ν (√(2*(L+(H:ℝ)))))
  pos : 0 < ν
  time : ν ≤ 1/3200

theorem SignalData.tail (b : SignalData P p t N ν m)
    (hl : 1 ≤ l) (hm : l^2 ≤ m) (ha : Supported (sites (inside x (l^2))) 0 A) (hM : ‖A‖ ≤ M) :
    SqrtTail x 0 ν (l+P.shift) (P.sensorCost*l^4*M) (sensor p (ground L H t N) A) := by
  have h := SqrtTail.of_support b.pos hl ha hM
  have ht := b.localMix.mix.transient_tail b.time h (le_refl 0)
  rw [add_zero,attenuation,mul_zero,exp_zero,mul_one] at ht
  have hf := le_add_of_nonneg_right (a := l) P.shift_pos.le
  have hy := (h.mono hf le_rfl).sub ht
  have he : A - p.transient 0 A = p.terminal A := by
    rw [Pulse.transient,Pulse.initial,one_apply_eq_self,sub_sub_cancel]
  rw [he] at hy
  have hi : SqrtTail x 0 ν l 1 (1:EndC L H) :=
    .of_support b.pos hl (.one _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_apply_eq_self,one_mul])
  have hg := (hi.smul (mean3 (ground L H t N) A)).mono hf
    (show _ ≤ M by rw [mul_one]; exact (mean3_bound (ground_three b.physical _) _).trans hM)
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
  ⟨sensor_preserves b.relax.choose_spec b.localMix.mix.gap ha.conserves hn,
    sensor_self b.localMix.mix.gap hs _,b.tail hl hm ha hM⟩

end FCI.Box
