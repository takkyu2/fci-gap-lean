module

public import FCI.Bose.Canonical.Schur
public import FCI.Bose.Canonical.Unfold

/-!
# One winding sum for the positive contraction of symmetric contacts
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

def singlePlane (t : Twist) (v : Full L H K) (x y : ℂ) :=
  2 * carrier (small x) (small y) *
    ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ

theorem row_move (L H K : ℕ) (y : ℂ) (j : Site) :
    row L H K t (y+periods (2*L) H j) = windPhase L H t j (small y) • row L H K t y := by
  rw [row,probe_move,mode_scale,row]

theorem singlePlane_factor (x y : ℂ) (j : Site) :
    singlePlane t v x (y+periods (2*L) H j) = weightImage L H t (small x) (small y) j *
      (2 * ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ) := by
  have hw : conj (windPhase L H t j (small y)) * windPhase L H t j (small y) = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  rw [singlePlane,row_move,LinearMap.smul_apply,removed_move,map_smul,inner_smul_left,
    inner_smul_right,weight_lift,small_add,show small (periods (2*L) H j) = wind L H j by rfl]
  linear_combination 2 * carrier (small x) (small y+wind L H j) * windPhase L H t j (small y) *
    ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ * hw

variable [NeZero L] [NeZero H]

theorem row_bound (L H K : ℕ) [NeZero L] [NeZero H] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, ∀ w : Full L H K, ‖row L H K t x w‖ ≤ M*‖w‖ := by
  let F (x : ℂ) := LinearMap.toContinuousLinearMap (row L H K t x)
  have hc : Continuous F := by
    simp only [F,row,mode,map_sum,map_smul]
    fun_prop
  have hp (x : ℂ) (j : Site) : ‖F (x+periods (2*L) H j)‖ = ‖F x‖ := by
    rw [show F (x+periods (2*L) H j) = windPhase L H t j (small x) • F x by
      unfold F; rw [row_move,map_smul],norm_smul,wind_norm,one_mul]
  obtain ⟨M,hM,h⟩ := periodic_bound (2*L) H hc.norm hp
  exact ⟨M,hM,fun x w => ((F x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    (h x) (norm_nonneg _))⟩

theorem single_dom : ∃ C, Dominated t v (singlePlane t v) C (1/4) := by
  obtain ⟨M,hM,h⟩ := row_bound t L H K
  refine ⟨2*(M*M),?_,by positivity,by norm_num,fun x y => ?_⟩
  · have hc : Continuous (fun p : ℂ × ℂ => carrier (small p.1) (small p.2)) :=
      carrier_cont.comp ((small_cont.comp continuous_fst).prodMk (small_cont.comp continuous_snd))
    unfold Function.uncurry singlePlane row
    fun_prop
  rw [singlePlane,norm_mul,norm_mul,Complex.norm_ofNat,carrier_norm,← small_sub,norm_small,
    bell,show -(‖y-x‖^2/2)/2 = -(1/4)*‖y-x‖^2 by ring]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (h y _) (h x _) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  ring

theorem single_sum (x y : ℂ) :
    HasSum (fun j => singlePlane t v x (y+periods (2*L) H j))
      (exchange (basis L H t) (probe L H t) (removed t v) (x,y)) := by
  have h := (pristine_sum (L := L) (H := H) t x y).mul_right
    (2 * ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ)
  rw [exchange,mul_comm (2:ℂ),mul_assoc]
  exact h.congr_fun (singlePlane_factor t v x y)

end FCI.Bose.Canonical
