module

public import FCI.Bose.Spin.Sensor
public import FCI.DemandBound

/-!
# Reduction of the spin hole-sector estimate to the detector supremum
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling

section
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Station L H} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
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
    Net.offsetMean V v (A+star A) = 2*Net.offsetMean V v A := by
  have he (w : Space L H) : expectation w (A+star A) = 2*expectation w A := by
    change Cooling.val (A+star A) w = 2*Cooling.val A w
    rw [val_add,Cooling.val,Cooling.val,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (A w) w,Complex.conj_re,two_mul]
  simp only [Net.offsetMean,sub_apply,Net.pairMean,smul_apply,sum_apply,he,← mul_sum,smul_eq_mul]
  ring

theorem SignalData.estimate (b : SignalData P p t N ν m) (hn : n < N)
    (hv : v ∈ ground L H t n) (hl : 1 ≤ l) (hm : l^2 ≤ m) (hM : 0 ≤ M)
    (h : ∀ x, Supported (sites (inside x (l^2))) 0 (X x) ∧ ‖X x‖ ≤ M) (q : ℕ) :
    |Net.offsetMean (ground L H t N) v (∑ x, X x)| ≤ P.sensorCost*l^4*M*(l+P.shift)^q*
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
  simp only [sensor_value b.twist (hy _).conserves hn hv,
    Y,paired_deviation,← mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  rw [map_sum]
  linarith only [he]
end

section
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Station L H} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}

def DemandBound (L H N : ℕ) [NeZero L] [NeZero H] (t : Twist) (ν : ℝ) (q : ℕ) (B : ℝ) :=
  ∀ n < N, demand (ground L H t N) (ground L H t n) ν q ≤ B*(N-(n:ℝ))

omit [NeZero L] [NeZero H] in
theorem deviation_coarse (hd : finrank ℂ V = 2) (v : Space L H) (A : EndC L H) :
    |Net.offsetMean V v A| ≤ 2*‖A‖*‖v‖^2 := by
  rw [Net.offsetMean,sub_apply,smul_apply,smul_eq_mul,← mean2_re]
  refine (abs_sub ..).trans ?_
  have hh := (Complex.abs_re_le_norm (mean2 V A)).trans (mean2_bound hd A)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  have he : |expectation v A| ≤ ‖A‖*‖v‖^2 := val_bound A v
  linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)]

theorem SignalData.hole_test {q : ℕ} {B F : ℝ} (b : SignalData P p t N ν m)
    (hb : 0 ≤ B) (hf : 0 ≤ F) (hm : 0 ≤ m) (hvol : L*(H:ℝ) ≤ F*m^2)
    (h : DemandBound L H N t ν q B) : HoleTest L H N t (q+4) (P.zCost q B F) := by
  intro n hn v hv l hl M hM Y hy
  have hk : 1 ≤ (N:ℝ)-n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+n ≤ N by omega)
  have hw : 0 < (N:ℝ)-n := zero_lt_one.trans_le hk
  have hs := P.shift_pos
  have hp := P.sensorCost_pos
  rw [LocalRates.zCost,add_mul,add_mul,add_mul,add_mul]
  rcases le_total (l^2) m with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (b.estimate hn hv hl he hM hy q).trans ?_
    have hu := (demand_bounds (ground L H t N) (ground L H t n) ν q).1
    have ht := pow_le_pow_left₀ (show 0 ≤ l+P.shift by positivity)
      (show l+P.shift ≤ (1+P.shift)*l by
        linarith only [le_mul_of_one_le_right hs.le hl]) q
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.sensorCost*l^4*M))
      (h n hn) hu (by positivity)) (sq_nonneg ‖v‖)).trans_eq ?_
    rw [mul_pow,pow_add]
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have hc : ‖∑ x, Y x‖ ≤ L*(H:ℝ)*M := by
      refine (norm_sum_le ..).trans ?_
      simpa [Cell] using (sum_le_sum fun x (_ : x ∈ univ) => (hy x).2)
    have ht : L*(H:ℝ) ≤ F*l^(q+4) := by
      refine hvol.trans (mul_le_mul_of_nonneg_left ?_ hf)
      have hh := pow_le_pow_left₀ hm he 2
      rw [← pow_mul] at hh
      exact hh.trans (pow_le_pow_right₀ hl (by omega))
    refine (deviation_coarse (Bose.ground_two b.physical t) v _).trans ?_
    have hh := hc.trans (mul_le_mul_of_nonneg_right ht hM)
    have hu := hh.trans (le_mul_of_one_le_left (by positivity) hk)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg ‖v‖)).trans_eq (by ring)
end

end FCI.Bose.Spin
