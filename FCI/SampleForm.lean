module

public import FCI.FormComparison

/-!
# Cooling error for a selected set of tests with no kernel condition
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {P : LocalRates} {r M W ν l N t : ℝ} {Y : Cell L H → EndC L H}
    {s : Finset (Cell L H)}

theorem JumpTerms.sample_form (b : JumpTerms p r M W) (hp : 0 < ν) (hv : ν ≤ r)
    (hl : 1 ≤ l) (hn : 0 ≤ N) (hm : 0 ≤ M) (ha : ∀ x ∈ s, SqrtTail x 0 ν l N (Y x))
    (hs : ∀ x ∈ s, star (Y x) = Y x) (v : Space L H) :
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
    (ht : 0 ≤ t) (v : Space L H) :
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

end FCI.Box
