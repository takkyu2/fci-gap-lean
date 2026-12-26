module

public import FCI.Cut

/-!
# Exponential tails in both weighted and uniform norms
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Harmonic
open Box _root_.FCI.Frame

def outside (R : ℕ) : Set Site := (↑(ball R) : Set Site)ᶜ

theorem outside_le {R : ℕ} (z : outside R) : (R:ℝ) ≤ radius z.val := by
  have h : z.val ∉ ball R := z.property
  rw [in_ball] at h
  exact Nat.cast_le.mpr (not_le.mp h).le

variable {s r : ℝ} {a : Site → ℂ} {f : Twist → ℂ}

theorem Expands.tail (h : Expands r f a) (hs : s ≤ r) (R : ℕ) :
    ∑' z : outside R, cost s a z.val ≤ exp (-(r-s)*R) * mass r a := by
  have he (z : outside R) :
      cost s a z.val ≤ exp (-(r-s)*R) * cost r a z.val := by
    rw [cost,cost,← mul_assoc,weight,weight,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [outside_le z]
  have hu : Summable (fun z : outside R => cost s a z.val) :=
    (h.lower hs).finite.subtype _
  have hv : Summable (fun z : outside R => cost r a z.val) := h.finite.subtype _
  apply (hu.tsum_le_tsum he (hv.mul_left _)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h.finite.tsum_subtype_le _ _ (cost_nn _ _))
    (Real.exp_pos _).le

theorem Expands.error (h : Expands r f a) (hr : 0 ≤ r) (R : ℕ) (t : Twist) :
    ‖f t - ∑ z ∈ ball R, character z t * a z‖ ≤ exp (-r*R) * mass r a := by
  have hu := (h.value t).summable.sum_add_tsum_compl (s := ball R)
  rw [(h.value t).tsum_eq] at hu
  rw [← hu,add_sub_cancel_left]
  have hv : Summable fun z : outside R => ‖character z.val t * a z.val‖ :=
    (h.value t).summable.norm.subtype _
  apply (norm_tsum_le_tsum_norm hv).trans
  simpa only [norm_mul,unit,one_mul,cost,weight,zero_mul,Real.exp_zero,sub_zero]
    using h.tail hr R

def total (r : ℝ) := ∑ i : Fin 2, ∑ j : Fin 2, mass r (fun z => hop z i j)
def weightedTail (s : ℝ) (R : ℕ) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑' z : outside R, cost s (fun w => hop w i j) z.val

theorem mass_le_total (r : ℝ) (i j : Fin 2) :
    mass r (fun z => hop z i j) ≤ total r := by
  apply le_trans (single_le_sum (f := fun j => mass r (fun z => hop z i j))
    (fun _ _ => mass_nn _ _) (mem_univ j))
  apply single_le_sum _ (mem_univ i)
  exact fun _ _ => sum_nonneg fun _ _ => mass_nn _ _

theorem cut_estimates :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ i j, Expands r (fun t => h t.1 t.2 i j) (fun z => hop z i j)) ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      ∀ R x y i j, ‖h x y i j - cut R x y i j‖ ≤ exp (-r*R)*C := by
  obtain ⟨r,hr,hh⟩ := hop_series
  have hu : total r < total r + 1 := by linarith
  have hp := (mass_nn r _).trans (mass_le_total r 0 0)
  refine ⟨r,total r+1,hr,hp.trans_lt hu,hh,?_,?_⟩
  · intro s hs R
    apply le_trans _ (mul_le_mul_of_nonneg_left hu.le (Real.exp_pos _).le)
    unfold total weightedTail
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hh i j).tail hs R
  · intro R x y i j
    rw [cut_entry R i j (x,y)]
    exact ((hh i j).error hr.le R (x,y)).trans
      (mul_le_mul_of_nonneg_left ((mass_le_total r i j).trans hu.le) (Real.exp_pos _).le)

end FCI.Harmonic
