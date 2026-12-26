module

public import FCI.DetectorLift

/-!
# Dual estimate from the detector supremum on a fixed hole sector
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}

variable {s : Finset (Cell L H)} {X : Cell L H → EndC L H}
    {W : Submodule ℂ (Space L H)}

theorem Detects.absolute (h : Detects V W ν l M s X) (hl : 1 ≤ l)
    (hm : 0 ≤ M) (hv : v ∈ W) (q : ℕ) :
    |∑ x ∈ s, Cooling.val (X x) v| ≤ M*l^q*demand V W ν q*‖v‖^2 := by
  rcases hm.eq_or_lt with he|hm
  · have hx (x) (h' : x ∈ s) : X x = 0 := norm_le_zero_iff.mp ((h x h').tail.norm.trans he.ge)
    rw [sum_eq_zero fun x h' => by simp [hx x h',Cooling.val],← he]
    simp
  by_cases hz : v = 0
  · simp [hz,Cooling.val]
  let z : ℂ := (‖v‖:ℂ)⁻¹
  have hzn : ‖z‖ = ‖v‖⁻¹ := by simp [z]
  have he (r : ℝ) (hr : |r| = 1) :
      r * ∑ x ∈ s, Cooling.val (X x) v ≤ M*l^q*demand V W ν q*‖v‖^2 := by
    have hu : Detects V W ν l M s (fun x => (r:ℂ) • X x) :=
      fun x hx => by simpa only [hr,one_mul] using (h x hx).scale r
    have hw : ‖z • v‖ = 1 := by rw [norm_smul,hzn,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hh := hu.sum hl hm (W.smul_mem z hv) hw q
    simp only [val_scale,hzn,inv_pow,val_smul,← mul_sum] at hh
    rw [inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2),mul_comm (‖v‖^2)] at hh
    exact hh
  rw [abs_le]
  exact ⟨by linarith only [he (-1) (by norm_num)],by simpa only [one_mul] using he 1 abs_one⟩

omit [NeZero L] [NeZero H] in
theorem paired_deviation (V : Submodule ℂ (Space L H)) (v : Space L H) (A : EndC L H) :
    deviation V v (A+star A) = 2*deviation V v A := by
  have he (w : Space L H) : expectation w (A+star A) = 2*expectation w A := by
    change Cooling.val (A+star A) w = 2*Cooling.val A w
    rw [val_add,Cooling.val,Cooling.val,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (A w) w,Complex.conj_re,two_mul]
  simp only [deviation,sub_apply,thirdMean,smul_apply,sum_apply,he,← mul_sum,smul_eq_mul]
  ring

theorem SignalData.estimate (b : SignalData P p t N ν m) (hn : n < N)
    (hv : v ∈ ground L H t n) (hl : 1 ≤ l) (hm : l^2 ≤ m) (hM : 0 ≤ M)
    (h : ∀ x, Supported (sites (inside x (l^2))) 0 (X x) ∧ ‖X x‖ ≤ M) (q : ℕ) :
    |deviation (ground L H t N) v (∑ x, X x)| ≤ P.sensorCost*l^4*M*(l+P.shift)^q*
      demand (ground L H t N) (ground L H t n) ν q*‖v‖^2 := by
  let Y := fun x => X x + star (X x)
  have hy (x) : Supported (sites (inside x (l^2))) 0 (Y x) :=
    (h x).1.add (by simpa only [neg_zero] using (h x).1.adj)
  have hd : Detects (ground L H t N) (ground L H t n) ν (l+P.shift)
      (P.sensorCost*l^4*(2*M)) univ (fun x => sensor p (ground L H t N) (Y x)) := by
    intro x _
    refine b.test hn hl hm (hy x) ?_ ?_
    · rw [show Y x = _ + _ from rfl,star_add (X x) (star (X x)),star_star,add_comm]
    · have ht := norm_add_le (X x) (star (X x))
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map] at ht
      exact ht.trans ((add_le_add (h x).2 (h x).2).trans_eq (two_mul _).symm)
  have hp := P.sensorCost_pos
  have he := hd.absolute (le_add_of_le_of_nonneg hl P.shift_pos.le) (by positivity) hv q
  simp only [sensor_value b.relax.choose_spec b.localMix.mix.gap (hy _).conserves hn hv,
    Y,paired_deviation,← mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  rw [map_sum]
  linarith only [he]

end FCI.Box
