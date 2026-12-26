module

public import FCI.SampleForm

/-!
# An integrated cooling bound for a patch of arbitrary local tests
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {P : LocalRates} {r M W ν l N t : ℝ} {Y : Cell L H → EndC L H}
    {s : Finset (Cell L H)}

theorem LocalCooling.sample (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x) (v : Space L H) :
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
    (v : Space L H) {ε : ℝ} (he : 0 < ε) :
    |(∑ x ∈ s, Cooling.val (Y x) v) - ∑ x ∈ s, p.limit (Y x) v| ≤
      ε*s.card*‖v‖^2 + (P.factor 0*N)^2/(4*ε)*l^16*Cooling.val p.rate v := by
  refine (h.sample hl hn ha hs v).trans ?_
  have hk := sq_nonneg (2*ε*(√(s.card:ℝ)*‖v‖) - P.factor 0*l^8*N*√(Cooling.val p.rate v))
  rw [sub_sq,mul_pow,mul_pow (P.factor 0*l^8*N) _,sq_sqrt (p.rate_nn _),
    mul_pow (√(s.card:ℝ)) _,sq_sqrt (Nat.cast_nonneg _)] at hk
  field_simp
  linarith only [hk]

variable {I : Type} [Fintype I]

def averageValue (v : I → Space L H) (A : EndC L H) := ∑ i, Cooling.val A (v i)
def finalValue (v : I → Space L H) (p : Pulse (Space L H)) (A : EndC L H) :=
  ∑ i, p.limit A (v i)

theorem LocalCooling.average (h : LocalCooling P p) (hl : 1 ≤ l) (hn : 0 ≤ N)
    (ha : ∀ x ∈ s, SqrtTail x 0 P.ν l N (Y x)) (hs : ∀ x ∈ s, star (Y x) = Y x)
    {v : I → Space L H} (hv : ∑ i, ‖v i‖^2 = 1) {ε : ℝ} (he : 0 < ε) :
    |(∑ x ∈ s, averageValue v (Y x)) - ∑ x ∈ s, finalValue v p (Y x)| ≤
      ε*s.card + (P.factor 0*N)^2/(4*ε)*l^16*averageValue v p.rate := by
  have hb := sum_le_sum (s := univ) fun i _ => h.sample_linear hl hn ha hs (v i) he
  rw [sum_add_distrib,← mul_sum,← mul_sum,hv,mul_one] at hb
  unfold averageValue finalValue
  rw [sum_comm (s := s),sum_comm (s := s),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans hb

end FCI.Box
