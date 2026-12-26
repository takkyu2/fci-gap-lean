module

public import FCI.Bose.Spin.Demand
public import FCI.SampleCooling

/-!
# Integrated cost of cooling a selected set of spin observations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling


section
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {P : LocalRates} {r M W ν l N t : ℝ} {Y : Cell L H → Action L H}
    {s : Finset (Cell L H)}

theorem JumpTerms.sample_form (b : JumpTerms p r M W) (hp : 0 < ν) (hv : ν ≤ r)
    (hl : 1 ≤ l) (hn : 0 ≤ N) (hm : 0 ≤ M) (ha : ∀ x ∈ s, SqrtTail x 0 ν l N (Y x))
    (hs : ∀ x ∈ s, star (Y x) = Y x) (v : Chamber L H) :
    ∑ x ∈ s, |Cooling.val (p.gen (Y x)) v| ≤
      6*N*M * (√W * (commTotal ν 0 * l^4) * (√(s.card:ℝ)*‖v‖) * √(Cooling.val p.rate v)) := by
  classical
  let u := fun x => if x ∈ s then ‖v‖ else (0:ℝ)
  have hu (x) : 0 ≤ u x := by unfold u; split <;> positivity
  have he : √(∑ x, u x^2) = √(s.card:ℝ)*‖v‖ := by
    have he' : (∑ x, u x^2) = ∑ _ ∈ s, ‖v‖^2 := by
      simp only [u,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,
        univ_inter]
    rw [he',sum_const,nsmul_eq_mul,sqrt_mul (by positivity),sqrt_sq (norm_nonneg _)]
  have hsum := b.schur hp hl 0 hu v
  rw [he] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 6*N*M by positivity))
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := s) ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
  · intro x hx
    refine (p.abs_form_comm (hs x hx) v).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hc := (ha x hx).commutator_norm ((b.tail hp hv i).mono hl le_rfl)
    have hd := (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg v))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      (p.pos _)).trans_eq ?_
    simp only [commWeight,pow_zero,one_mul,u,ite_eq_left hx]
    ring
  · intro x _ hx
    simp [u,hx]

theorem LocalCooling.sample_decay (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x)
    (ht : 0 ≤ t) (v : Chamber L H) :
    ∑ x ∈ s, |Cooling.val (p.gen (p.transient t (Y x))) v| ≤
      P.cost 0*l^8*N*(√(s.card:ℝ)*‖v‖)*√(Cooling.val p.rate v)*attenuation (P.ν/2) t := by
  obtain ⟨b⟩ := h.jumps
  have hz : 0 ≤ l := by linarith
  have hf := transientCost_pos (r := P.r₀) (D := P.D) P.ceiling
  have ha' (x) (hx : x ∈ s) := h.mix.transient_tail P.time (ha x hx) ht
  refine (b.sample_form P.decay P.space
    (by have := P.shift_pos; unfold LocalRates.shift at this; linarith)
    (mul_nonneg (by positivity) (attenuation_pos ..).le) P.size ha'
    (fun x hx => h.mix.gap.transient_star (hs x hx) _) v).trans ?_
  have he := momentTime_bound P.decay P.shift_pos.le hl ht (by decide : 0 < 4)
  have hh : 0 ≤ 6*transientCost P.r₀ P.D P.C*l^4*N*P.M*√P.W*
      commTotal P.ν 0*(√(s.card:ℝ)*‖v‖)*√(Cooling.val p.rate v) := by
    have := P.size
    have := commTotal_nn P.ν 0
    positivity
  have hm := mul_le_mul_of_nonneg_left he hh
  unfold LocalRates.cost LocalRates.shift at *
  exact le_trans (le_of_eq (by ring)) (hm.trans_eq (by ring))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {P : LocalRates} {r M W ν l N t : ℝ} {Y : Cell L H → Action L H}
    {s : Finset (Cell L H)}

theorem LocalCooling.sample (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x) (v : Chamber L H) :
    |(∑ x ∈ s, Cooling.val (Y x) v) - ∑ x ∈ s, p.limit (Y x) v| ≤
      P.factor 0*l^8*N*(√(s.card:ℝ)*‖v‖)*√(Cooling.val p.rate v) := by
  have hf (t : ℝ) := HasDerivAt.fun_sum (u := s)
    (fun x _ => h.mix.gap.transient_derivative (Y x) v t)
  have ht := tendsto_finsetSum s (fun x _ => h.mix.gap.tends (Y x) v)
  have hp := P.cost_nn 0
  have he := decaying_derivative
    (b := P.cost 0*l^8*N*(√(s.card:ℝ)*‖v‖)*√(Cooling.val p.rate v))
    (by positivity) (half_pos P.decay) hf ht
    (fun t ht => (abs_sum_le_sum_abs ..).trans (h.sample_decay hl hn ha hs ht v))
  simp only [Pulse.initial,one_apply_eq_self] at he
  exact he.trans_eq (by unfold LocalRates.factor; ring)

theorem LocalCooling.sample_linear (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x)
    (v : Chamber L H) {ε : ℝ} (he : 0 < ε) :
    |(∑ x ∈ s, Cooling.val (Y x) v) - ∑ x ∈ s, p.limit (Y x) v| ≤
      ε*s.card*‖v‖^2 + (P.factor 0*N)^2/(4*ε)*l^16*Cooling.val p.rate v := by
  refine (h.sample hl hn ha hs v).trans ?_
  have hk := sq_nonneg (2*ε*(√(s.card:ℝ)*‖v‖) - P.factor 0*l^8*N*√(Cooling.val p.rate v))
  rw [sub_sq,mul_pow,mul_pow (P.factor 0*l^8*N) _,sq_sqrt (p.rate_nn _),
    mul_pow (√(s.card:ℝ)) _,sq_sqrt (Nat.cast_nonneg _)] at hk
  field_simp
  linarith only [hk]
end

end FCI.Bose.Relax

namespace FCI.Bose.Spin
open Box Screen Cooling Bridge

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Station L H}
    {P : LocalRates} {l N : ℝ} {Y : Cell L H → EndC L H}
    {s : Finset (Cell L H)} {I : Type} [Fintype I]

def finalValue (v : I → Space L H) (p : Station L H) (A : EndC L H) :=
  ∑ i, p.limit A (v i)

theorem LocalCooling.average (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x)
    {v : I → Space L H} (hv : ∑ i, ‖v i‖^2 = 1) {ε : ℝ} (he : 0 < ε) :
    |(∑ x ∈ s, averageValue v (Y x)) - ∑ x ∈ s, finalValue v p (Y x)| ≤
      ε*s.card + (P.factor 0*N)^2/(4*ε)*l^16*averageValue v p.rate := by
  have hb := sum_le_sum (s := univ) fun i _ => h.sample_linear hl hn (Y:= fun x => encode (Y x))
    (fun x hx => (ha x hx).encode) (fun x hx => by rw [← encode_star,hs x hx]) (Bridge.put _ (v i)) he
  simp only [val_encode,put_norm,← val_read p.actual.rate] at hb
  rw [sum_add_distrib,← mul_sum,← mul_sum,hv,mul_one] at hb
  unfold averageValue finalValue
  rw [sum_comm (s := s),sum_comm (s := s),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans hb


end FCI.Bose.Spin
