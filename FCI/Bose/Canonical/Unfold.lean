module

public import FCI.Bose.Canonical.Reproduction

/-!
# Exact unfolding of one coherent factor of the double contraction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

theorem move_kernel (x y : ℂ) (j : Site) :
    pristine (basis L H t) (x,y+periods (2*L) H j) =
      conj (windPhase L H t j (small y)) * pristine (basis L H t) (x,y) := by
  simp only [pristine,kernel,basis_move,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

def first (t : Twist) (v : Full L H K) (x y : ℂ) :=
  carrier (small x) (small y) * pristine (basis L H t) (x,y) *
    ⟪removed t v x,removed t v y⟫_ℂ

theorem first_cont : Continuous (Function.uncurry (first t v)) :=
  ((carrier_cont.comp ((small_cont.comp continuous_fst).prodMk
    (small_cont.comp continuous_snd))).mul (pristine_cont (basis_cont L H t))).mul
      (((removed_cont t v).comp continuous_fst).inner ((removed_cont t v).comp continuous_snd))

theorem first_factor (x y : ℂ) (j : Site) :
    first t v x (y+periods (2*L) H j) = weightImage L H t (small x) (small y) j *
      (pristine (basis L H t) (x,y) * ⟪removed t v x,removed t v y⟫_ℂ) := by
  have hw : conj (windPhase L H t j (small y)) * windPhase L H t j (small y) = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  rw [first,move_kernel,removed_move,inner_smul_right,weight_lift,small_add,
    show small (periods (2*L) H j) = wind L H j by rfl]
  linear_combination carrier (small x) (small y+wind L H j) *
    pristine (basis L H t) (x,y) * windPhase L H t j (small y) *
    ⟪removed t v x,removed t v y⟫_ℂ * hw

variable [NeZero L] [NeZero H]

theorem pristine_sum (x y : ℂ) :
    HasSum (weightImage L H t (small x) (small y)) (pristine (basis L H t) (x,y)) := by
  rw [pristine_eq]
  simpa only [coeff_base,pow_zero,mul_one] using
    overlap_series L H t (small x) (small y) 0 0

theorem first_sum (x y : ℂ) :
    HasSum (fun j => first t v x (y+periods (2*L) H j))
      (overlap (basis L H t) (removed t v) (x,y)) := by
  have h := (pristine_sum (L := L) (H := H) t x y).mul_right
    (pristine (basis L H t) (x,y) * ⟪removed t v x,removed t v y⟫_ℂ)
  rw [overlap,sq,mul_assoc]
  exact h.congr_fun (first_factor t v x y)

def remainder (t : Twist) (v : Full L H K) (x y : ℂ) := first t v x y - direct t v x y

theorem remainder_bound (hl : m ≤ L) (hh : m ≤ H) :
    Dominated t v (remainder t v) (windingError (m/2) 0 0) (1/8) := by
  refine ⟨(first_cont t v).sub (direct_cont t v),windingError_nn ..,by norm_num,fun x y => ?_⟩
  rw [remainder,first,direct,sq,← sub_mul,← mul_sub,norm_mul,norm_mul,
    carrier_norm,← small_sub,norm_small]
  refine mul_le_mul ?_ (norm_inner_le_norm ..) (norm_nonneg _)
    (mul_nonneg (windingError_nn ..) (bell_pos ..).le)
  refine (mul_le_mul_of_nonneg_left (base_bound hl hh t x y) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,bell]
  congr 2
  ring

end FCI.Bose.Canonical
