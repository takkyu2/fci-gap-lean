module

public import FCI.Schur

/-!
# The two-contraction term equals the contact up to a relative Gaussian error
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame Radial

def detLoss (m : ℕ) := windingError m 1 1 + windingError m 1 0 * exp 2

theorem detLoss_nn (m : ℕ) : 0 ≤ detLoss m :=
  add_nonneg (windingError_nn ..) (mul_nonneg (windingError_nn ..) (exp_pos _).le)

theorem detLoss_small : Tendsto (fun m => 16 * detLoss m) atTop (𝓝 0) := by
  simpa [detLoss] using (((windingError_zero 1 1).add
    ((windingError_zero 1 0).mul_const (exp 2))).const_mul 16)

theorem det_envelope (m : ℕ) (z : ℂ) :
    (windingError m 1 1 + ‖z‖ * windingError m 1 0) * exp (-‖z‖^2/4) ≤
      detLoss m * bell (1/8) z := by
  rw [detLoss,bell,add_mul,add_mul,mul_comm ‖z‖,mul_assoc,mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (windingError_nn ..)
    rw [exp_le_exp]
    nlinarith [sq_nonneg ‖z‖]
  apply mul_le_mul_of_nonneg_left _ (windingError_nn ..)
  refine (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp ‖z‖)) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  nlinarith [sq_nonneg (‖z‖-4)]

variable {L H m : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

def detRemainder (t : Deformation) (v : Space L H) (x y : ℂ) :=
  oneKernel t v x y - directKernel t v x y

theorem det_dominated (hl : m ≤ L) (hh : m ≤ H) :
    Dominated t v (detRemainder t v) (detLoss m) (1/8) := by
  refine ⟨(oneKernel_cont t v).sub (direct_cont t v),detLoss_nn _,by norm_num,fun x y => ?_⟩
  rw [detRemainder,oneKernel,directKernel,← sub_mul,norm_mul]
  exact mul_le_mul ((oneDet_error t hl hh x y).trans (det_envelope m (y-x))) (norm_inner_le_norm ..)
    (norm_nonneg _) (mul_nonneg (detLoss_nn _) (bell_pos ..).le)

theorem unfold_pair (x : ℂ) :
    ∫ y in tile L H 0, kernelDet t v (x,y) =
      (∫ y, detRemainder t v x y) + ((π/2:ℝ):ℂ) * mDensity t v x := by
  have hi := (det_dominated t v (Nat.zero_le L) (Nat.zero_le H)).row_int x
  have he : ∀ y, detRemainder t v x y + directKernel t v x y = oneKernel t v x y :=
    fun y => sub_add_cancel ..
  have hi' : Integrable (oneKernel t v x) := by
    exact hi.add (direct_int t v x) |>.congr
      (Filter.Eventually.of_forall (fun y => he y))
  rw [fold_plane L H hi' (oneKernel_sum t v x),← reproduce_pair t v x,
    ← integral_add hi (direct_int t v x)]
  simp only [he]

theorem pairCost_formula :
    pairCost t v = mContact t v + pairWeight^2 *
      (∫ x in tile L H 0, ∫ y, detRemainder t v x y).re := by
  have hi := (det_dominated t v (Nat.zero_le L) (Nat.zero_le H)).mixed_int
  have hj : IntegrableOn (fun x => ((π/2:ℝ):ℂ) * (mDensity t v x:ℂ)) (tile L H 0) :=
    (mDensity_integrable t v).ofReal.const_mul ((π/2:ℝ):ℂ)
  rw [pairCost_iter]
  simp_rw [unfold_pair]
  rw [integral_add hi hj,integral_const_mul,integral_complex_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]
  unfold mContact pairWeight
  field_simp
  ring

theorem pairCost_error (hl : m ≤ L) (hh : m ≤ H) :
    |pairCost t v - mContact t v| ≤ 16 * detLoss m * mContact t v := by
  rw [pairCost_formula,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _ |>.trans
    (det_dominated t v hl hh).total) (sq_nonneg _)).trans_eq (by
      unfold pairWeight mContact
      field_simp
      ring)

theorem pairCost_lower {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v : Space L H, (1-ε)*mContact t v ≤ pairCost t v := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp (detLoss_small.eventually_lt_const he)
  refine ⟨m₀,fun L H _ _ hl hh t v => ?_⟩
  have h := (abs_le.mp (pairCost_error t v hl hh)).1
  linarith only [h,mul_le_mul_of_nonneg_right (h₀ m₀ le_rfl).le (mContact_nonneg t v)]

end FCI.Box
