module

public import FCI.Trial

/-!
# Summing the local charges with no factor of volume
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] {U : Finset ℂ}

def trial (t : Twist) (v : Space L H) (x : Cell L H) : Trial :=
  ⟨L,H,inferInstance,inferInstance,t,x,v⟩

def stageCost (U : Finset ℂ) (b : Scan) (t : Twist) (v : Space L H) :=
  residual t v + if b = .two then sense U .three t v else 0

theorem stage_nn (U : Finset ℂ) (b : Scan) (t : Twist) (v : Space L H) :
    0 ≤ stageCost U b t v :=
  add_nonneg (residual_nn ..) (by split; exact sense_nn ..; exact le_rfl)

def exceptional (z : ℂ) := ((Nat.factorial 2:ℝ)^2 * ceilingScale (1+‖z‖) * netFactor)

theorem exceptional_nn (z : ℂ) : 0 ≤ exceptional z :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) netFactor_pos.le

theorem Net.bill_sum (h : Net U) (b : Scan) (s : Site) (t : Twist) (v : Space L H) :
    (∑ x, Trial.bill b s (trial t v x)) ≤ (1+exceptional (Z s)) * stageCost U b t v := by
  have he : ∑ x, siteError t v (land x s) = residual t v :=
    (land_sum s (siteError t v)).trans (site_sum t v)
  have hn := mul_nonneg (exceptional_nn (Z s)) (residual_nn t v)
  cases b with
  | two =>
    have ht : (∑ x, ‖iteratedDeriv 2 (probe .three t v x) (Z s)‖^2) ≤
        exceptional (Z s) * sense U .three t v := h.derivatives .three t v _ _
    simp only [Trial.bill,trial,ite_true,sum_add_distrib,he,stageCost]
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (residual_nn ..)
      (le_add_of_nonneg_right (exceptional_nn _))) (ht.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sense_nn ..)))
  | three =>
    simp only [Trial.bill,trial,reduceCtorEq,ite_false,add_zero,he,stageCost]
    linarith only [hn]

theorem fine_bound (b : Scan) (c : ℂ) (n : ℕ) {K : ℝ} (hk : 0 ≤ K) (s : Site) :
    ∃ A ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H]
      (t : Twist) (v : Space L H) (x : Cell L H),
      fine b c n K t (land x) (probe b t v x) s ≤ A * Trial.bill b s (trial t v x) := by
  have hp := Trial.paid b s
  obtain ⟨A,hA,h₁⟩ := hp.expense Trial.diff (Trial.rows (Z s)) (Trial.readout s)
  obtain ⟨B,hB,h₂⟩ := hp.loss (Trial.rows c)
  have hm := Grid.mix_nn c n s
  refine ⟨(K*A+Grid.mix c n s*B)/4,by positivity,fun {L H} _ _ t v x => ?_⟩
  rw [fine,div_mul_eq_mul_div,add_mul,mul_assoc K,mul_assoc (Grid.mix c n s)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ (trial t v x)) hk)
    (mul_le_mul_of_nonneg_left (h₂ (trial t v x)) hm)

theorem Net.fines (h : Net U) (b : Scan) (c : ℂ) (n : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∃ A ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (v : Space L H),
    (∑ x, ∑ s ∈ Grid.disk c (Grid.radius n), fine b c n K t (land x) (probe b t v x) s)
      ≤ A * stageCost U b t v := by
  choose A hA ha using fine_bound b c n hk
  refine ⟨∑ s ∈ Grid.disk c (Grid.radius n), A s * (1+exceptional (Z s)),sum_nonneg
    (fun s _ => mul_nonneg (hA s) (add_nonneg zero_le_one (exceptional_nn _))),
    fun {L H} _ _ t v => ?_⟩
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun s _ => ?_
  apply (sum_le_sum fun x _ => ha s t v x).trans
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bill_sum b s t v) (hA _)

end FCI.Box
