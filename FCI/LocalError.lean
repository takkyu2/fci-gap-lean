module

public import FCI.Sensor

/-!
# The lattice residual controls the local contact after detection

Both occupied orbitals are counted explicitly. The projected pair is an
intermediate sample used to evaluate the cost, with its physical scaling.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} (t : Twist) (v : Space L H) (x : Cell L H)

def leakage (t : Twist) (v : Space L H) (x : Cell L H) (i : Fin 2) :=
  ‖mode ((1-lower L H t) (x,i)) v‖^2

def siteError (t : Twist) (v : Space L H) (x : Cell L H) :=
  sample (lower L H t) v x + leakage t v x 0 + leakage t v x 1

theorem site_nn : 0 ≤ siteError t v x := by
  have hs := scale_pos
  unfold siteError leakage sample
  positivity

theorem site_sample : sample (lower L H t) v x ≤ siteError t v x :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

theorem site_leak (i : Fin 2) : leakage t v x i ≤ siteError t v x := by
  have hp : 0 ≤ sample (lower L H t) v x := div_nonneg (sq_nonneg _) scale_pos.le
  unfold siteError
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    linarith [show 0 ≤ leakage t v x 0 from sq_nonneg _,show 0 ≤ leakage t v x 1 from sq_nonneg _]

variable [NeZero L] [NeZero H]

theorem site_sum : ∑ x, siteError t v x = residual t v := by
  conv_rhs => rw [residual,excessCost,(lower_proj t).compl.count,Fintype.sum_prod_type]
  simp only [siteError,leakage,Fin.sum_univ_two,samples,sum_add_distrib]
  ring

theorem double_site :
    ‖ann (x,1) (ann (x,0) v)‖^2 ≤ 3 * siteError t v x := by
  let P := lower L H t
  let p := mode (P (x,0))
  let q := mode (P (x,1))
  let u := mode ((1-P) (x,0))
  let w := mode ((1-P) (x,1))
  have hp : Projector P := lower_proj t
  have he : ann (x,1) (ann (x,0) v) =
      q (p v) - p (w v) + ann (x,1) (u v) := by
    rw [Fock.split P (x,0),LinearMap.add_apply,map_add,Fock.split P (x,1)]
    simp only [LinearMap.add_apply]
    unfold p q u w
    rw [mode_mode ((1-P) (x,1)) (P (x,0)),← sub_eq_add_neg]
  have ht : ‖ann (x,1) (ann (x,0) v)‖ ≤ ‖q (p v)‖ + ‖w v‖ + ‖u v‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add le_rfl (contract _ (hp.row _) _)))
      (ann_contract ..))
  have hq : ‖q (p v)‖^2 ≤ sample P v x := by
    have hs : pairScale ≤ 1 := by
      unfold pairScale frameFloor
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (967/1000)^2)]
      linarith [weight_range.2,sq_nonneg p₁]
    rw [sample,le_div_iff₀ scale_pos]
    exact mul_le_of_le_one_right (sq_nonneg _) hs
  change _ ≤ 3 * (sample P v x + ‖u v‖^2 + ‖w v‖^2)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,hq,
    sq_nonneg (‖q (p v)‖-‖u v‖),sq_nonneg (‖q (p v)‖-‖w v‖),sq_nonneg (‖u v‖-‖w v‖)]

theorem probe_sample (s : Site) :
    ‖probe .two t v x (Z s)‖^2 =
    exp (2*‖Z s‖^2) * sample (lower L H t) v (land x s) := by
  have he := reading_shift .two t v x s 0
  rw [zero_add,reading_sample,reading,Scan.p,Nat.cast_ofNat,neg_mul,exp_neg,← div_eq_inv_mul] at he
  rw [mul_comm]
  exact (div_eq_iff (exp_pos _).ne').mp he

end FCI.Box
