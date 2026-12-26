module

public import FCI.Bose.Spin.Propagation

/-!
# Normalized doublet trace and its directional derivatives
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}

omit [NeZero L] [NeZero H]

def tr2 : EndC L H →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun A := (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) A.toLinearMap
    map_add' := fun A B => by
      change _ * (LinearMap.trace ℂ (Space L H)) (A.toLinearMap+B.toLinearMap) = _
      rw [map_add,mul_add]
    map_smul' := fun z A => by
      change _ * (LinearMap.trace ℂ (Space L H)) (z • A.toLinearMap) = z * _
      rw [map_smul,smul_eq_mul]
      ring }

theorem tr2_apply (A : EndC L H) :
    tr2 A = (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) A.toLinearMap := rfl

theorem cyclic (A B : EndC L H) : tr2 (A*B) = tr2 (B*A) := by
  rw [tr2_apply,tr2_apply]
  exact congrArg ((2:ℂ)⁻¹ * ·) (LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap)

theorem trace_move (D K A : EndC L H) : tr2 (Resolution.bracket D K * A) = tr2 (K * Resolution.bracket A D) := by
  rw [Resolution.bracket,Resolution.bracket,sub_mul,mul_sub,map_sub,map_sub,mul_assoc,cyclic D,← mul_assoc,← mul_assoc]

theorem tr2_norm (h : finrank ℂ V = 2) (A : EndC L H) :
    ‖tr2 (V.starProjection*A)‖ ≤ ‖A‖ := mean2_bound h A

theorem tangent_norm (h : finrank ℂ V = 2)
    (ht : D*V.starProjection + V.starProjection*D = D) (A : EndC L H) :
    ‖tr2 (D*A)‖ ≤ 2*‖D‖*‖A‖ := by
  have he : tr2 (D*A) = tr2 (V.starProjection*(A*D)) + tr2 (V.starProjection*(D*A)) := by
    conv_lhs => rw [← ht,add_mul,map_add,mul_assoc,cyclic D,mul_assoc,mul_assoc]
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add ((tr2_norm h _).trans (norm_mul_le ..))
    ((tr2_norm h _).trans (norm_mul_le ..))).trans_eq (by ring))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}

variable {c : ℝ}

omit [NeZero L] [NeZero H] in
theorem trace_variation (hg : Gap V K c η δ) (ht : finrank ℂ V = 2)
    (hv : Variation K V.starProjection A D) (B : EndC L H) (n : ℕ) :
    ‖tr2 (D*B)‖ ≤ 2*(4/δ*(‖A‖/4^n))*‖B‖ + ‖Resolution.bracket B (driver K δ A n)‖ := by
  let X := driver K δ A n
  let Y := Resolution.bracket X V.starProjection
  have hw := hv.subtract (projection_sq V) (proj_star V) hg.self hg.comm
    (driver_skew hg.self hv.self δ n)
  have he : tr2 (D*B) = tr2 ((D-Y)*B) + tr2 (V.starProjection*Resolution.bracket B X) := by
    rw [← trace_move,← map_add,← add_mul,sub_add_cancel]
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ (tr2_norm ht _))
  exact (tangent_norm ht hw.tangent B).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg.driver_error hv n) (by norm_num)) (norm_nonneg B))

theorem distant_trace (hg : Gap V K c η δ) (ht : finrank ℂ V = 2)
    (hv : Variation K V.starProjection A D) (hb : Disk x (R/16) B)
    (ha : Distant x R A) (h : Reach K δ R ε n) (he : (1:ℝ)/4^n ≤ ε) :
    ‖tr2 (D*B)‖ ≤ (2*(4/δ+n*duration δ)*‖A‖*‖B‖)*ε := by
  have hd := hg.positive
  refine (trace_variation hg ht hv B n).trans ((add_le_add le_rfl (h.far hb ha)).trans ?_)
  have hi := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(4/δ)*‖A‖*‖B‖)
  rw [div_eq_mul_inv (1:ℝ)] at hi
  simp only [one_mul] at hi
  rw [div_eq_mul_inv ‖A‖]
  linarith only [hi]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}

omit [NeZero L] [NeZero H] in
theorem trace_along {F J : Field L H} (hf : Along F d t X)
    (hj : Along J d t (Resolution.bracket G (J t))) :
    Along (fun t => tr2 (F t * J t)) d t (tr2 ((X-Resolution.bracket G (F t))*J t)) := by
  have hi : tr2 ((X-Resolution.bracket G (F t))*J t) =
      tr2 (X*J t + F t * Resolution.bracket G (J t)) := by
    rw [sub_mul,map_sub,trace_move,bracket_flip (J t)]
    erw [mul_neg (F t) (Resolution.bracket G (J t)),map_neg,sub_neg_eq_add,map_add]
  rw [hi]
  unfold Along at *
  have h := hf.mul hj
  simp only [zero_smul,add_zero] at h
  exact (tr2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

theorem background (hg : Gap V K c η δ) (ht : finrank ℂ V = 2)
    (hv : Variation K V.starProjection A X)
    (hs : star G = -G) (hb : Disk x (R/16) B) (ha : Distant x R (A+adjointAction K G))
    (h : Reach K δ R ε n) (he : (1:ℝ)/4^n ≤ ε) :
    ‖tr2 ((X-Resolution.bracket G V.starProjection)*B)‖ ≤
      (2*(4/δ+n*duration δ)*‖A+adjointAction K G‖*‖B‖)*ε :=
  distant_trace hg ht (hv.subtract (projection_sq V) (proj_star V) hg.self hg.comm hs) hb ha h he
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

omit [NeZero L] [NeZero H]

theorem act_trace (A : Square L H) : tr2 (act A) = (2:ℂ)⁻¹ * A.trace := by
  rw [tr2_apply,act_apply]
  change (2:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (toLpLin 2 2 A) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (PiLp.basisFun 2 ℂ (Config L H)),
    toLpLin_eq_toLin,LinearMap.toMatrix_toLin]
end

end Response

end FCI.Bose.Spin
