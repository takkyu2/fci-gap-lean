module

public import FCI.SingleKernel

/-!
# One winding sum for the exchange term
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Radial JetSeries

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def exchange (n k : ℕ) (x y : ℂ) :=
  ⟪dressed L H t y k (bn t v x),dressed L H t x n (bn t v y)⟫_ℂ

theorem exchange_move (n k : ℕ) (x y : ℂ) (j : Site) :
    exchange t v n k x (y+periods L H j) = windPhase L H t j y * exchange t v n k x y := by
  have hu : conj (windPhase L H t j y) * windPhase L H t j y = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  rw [exchange,exchange,dressed_shift,bn_move,LinearMap.smul_apply,map_smul,
    inner_smul_left,inner_smul_right,sq,← mul_assoc,← mul_assoc,hu,one_mul]

theorem exchange_cont (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) :
    Continuous (Function.uncurry (exchange t v n k)) :=
  (dressed_cont t k hk continuous_snd ((bn_cont t v).comp continuous_fst)).inner
    (dressed_cont t n hn continuous_fst ((bn_cont t v).comp continuous_snd))

theorem crossKernel_eq (x y : ℂ) :
    crossKernel t v (x,y) =
      overlapJet L H t x y 0 0 * exchange t v 1 1 x y -
      overlapJet L H t x y 1 0 * exchange t v 0 1 x y -
      overlapJet L H t x y 0 1 * exchange t v 1 0 x y +
      overlapJet L H t x y 1 1 * exchange t v 0 0 x y := by
  simp only [crossKernel,overlapJet,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [outLeg,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,exchange]
  ring

def exchangeImage (n k : ℕ) (x y : ℂ) :=
  carrier x y * imageCoeff (y-x) n k * exchange t v (1-n) (1-k) x y

def singlePlane (x y : ℂ) :=
  exchangeImage t v 0 0 x y - exchangeImage t v 1 0 x y -
    exchangeImage t v 0 1 x y + exchangeImage t v 1 1 x y

variable [NeZero L] [NeZero H]

theorem exchange_series (n k : ℕ) (x y : ℂ) :
    HasSum (fun j => exchangeImage t v n k x (y+periods L H j))
      (overlapJet L H t x y n k * exchange t v (1-n) (1-k) x y) := by
  have he (j : Site) : exchangeImage t v n k x (y+periods L H j) =
      weightImage L H t x y j * imageCoeff (separation L H x y j) n k *
        exchange t v (1-n) (1-k) x y := by
    rw [exchangeImage,exchange_move,weight_lift,separation]
    ring
  simp_rw [he]
  exact (overlap_series L H t x y n k).mul_right _

theorem singlePlane_sum (x y : ℂ) :
    HasSum (fun j => singlePlane t v x (y+periods L H j)) (crossKernel t v (x,y)) := by
  rw [crossKernel_eq]
  simpa only [singlePlane,Nat.sub_zero,Nat.sub_self] using
    ((((exchange_series t v 0 0 x y).sub (exchange_series t v 1 0 x y)).sub
      (exchange_series t v 0 1 x y)).add (exchange_series t v 1 1 x y))

def jetBound (n : ℕ) := √((n.factorial:ℝ)+windingError 0 n n)

theorem dressed_bounded (x : ℂ) (n : ℕ) :
    ‖dressed L H t x n v‖ ≤ jetBound n * ‖v‖ := by
  have h := Real.sqrt_le_sqrt (dressed_norm t (Nat.zero_le L) (Nat.zero_le H) x n v)
  rw [sqrt_sq (norm_nonneg _),sqrt_mul (add_nonneg (by positivity) (windingError_nn ..)),
    sqrt_sq (norm_nonneg _)] at h
  exact h

theorem exchange_bound (n k : ℕ) (x y : ℂ) :
    ‖exchange t v n k x y‖ ≤ jetBound k * jetBound n * (‖bn t v x‖ * ‖bn t v y‖) := by
  have hb : 0 ≤ jetBound k := sqrt_nonneg _
  refine (norm_inner_le_norm ..).trans ((mul_le_mul (dressed_bounded t _ _ _)
    (dressed_bounded t _ _ _) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem exchange_dom (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) :
    Dominated t v (exchangeImage t v n k)
      ((k.factorial:ℝ) * JetSeries.price 1 n * (jetBound (1-k) * jetBound (1-n))) (1/4) := by
  have hc : Continuous (fun p : ℂ × ℂ => imageCoeff (p.2-p.1) n k) := by
    interval_cases n <;> interval_cases k <;> simp only [coeff_base,coeff_01,coeff_11] <;> fun_prop
  refine ⟨(carrier_cont.mul hc).mul (exchange_cont t v _ _ (by omega) (by omega)),
    by unfold JetSeries.price jetBound; positivity,by norm_num,fun x y => ?_⟩
  rw [exchangeImage,norm_mul]
  refine (mul_le_mul (bound_image (carrier_norm x y) n k)
    (exchange_bound t v _ _ x y) (norm_nonneg _) (by unfold JetSeries.price; positivity)).trans_eq ?_
  rw [bell,show -(1/4)*‖y-x‖^2 = -‖y-x‖^2/4 by ring]
  ring

end FCI.Box
