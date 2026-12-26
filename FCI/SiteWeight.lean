module

public import FCI.Influence
public import FCI.Radial

/-!
# Exponential site weights on the triangular torus
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Screen Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {r m R a : ℝ} {u : Cell L H}

def siteWeight (r a : ℝ) (U : Finset (Cell L H)) (y : Cell L H) :=
  a * ∑ z ∈ U, decay r z y

theorem siteWeight_pos (r : ℝ) (ha : 0 < a) {U : Finset (Cell L H)}
    (h : U.Nonempty) (y : Cell L H) :
    0 < siteWeight r a U y :=
  mul_pos ha (sum_pos (fun _ _ => decay_pos ..) h)

theorem siteWeight_here (r : ℝ) (ha : 0 ≤ a) {U : Finset (Cell L H)} {y : Cell L H} (h : y ∈ U) :
    a ≤ siteWeight r a U y := by
  refine le_mul_of_one_le_right ha ?_
  simpa [decay,sep_self] using
    single_le_sum (s := U) (f := fun z => decay r z y) (fun _ _ => (decay_pos ..).le) h

theorem siteWeight_move (hr : 0 ≤ r) (ha : 0 ≤ a) (U : Finset (Cell L H)) (y z : Cell L H) :
    siteWeight r a U z ≤ exp (r*sep y z) * siteWeight r a U y := by
  rw [siteWeight,siteWeight,mul_left_comm,mul_sum _ _ (exp _)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) ha
  rw [decay,decay,← exp_add,exp_le_exp,sep_symm y z]
  linarith only [mul_le_mul_of_nonneg_left (sep_tri w z y) hr]

theorem siteWeight_tail (hr : 0 < r) (ha : 0 ≤ a) (u : Cell L H) (m R : ℝ) :
    ∑ y ∈ (inside u R)ᶜ, siteWeight r a (inside u m) y ≤
      a * (inside u m).card * volumeSum (r/2) * exp (-(r/2)*(R-m)) := by
  simp only [siteWeight,← mul_sum]
  rw [sum_comm,mul_assoc a,mul_assoc a]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  have hs := sum_le_sum_of_subset_of_nonneg (f := decay (r/2) z)
    (subset_univ (inside u R)ᶜ) (fun y _ _ => (decay_pos ..).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hs.trans (decay_sum (half_pos hr) z)))
    (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun y hy => ?_
  have he : R < sep u y := lt_of_not_ge (fun hh => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have hx := (mem_filter.mp hz).2
  rw [decay,decay,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left
    (show R-m ≤ sep z y by linarith only [he,hx,sep_tri u z y]) hr.le]

theorem ball_weight (hr : 0 < r) (ha : 0 ≤ a) (U : Finset (Cell L H))
    {W : Finset (Cell L H)} {x y : Cell L H}
    (hw : ∀ z ∈ W, sep x z ≤ R) (hy : y ∈ W) :
    ∑ z ∈ W, siteWeight r a U z ≤
      exp (4*r*R) * decay r x y * (volumeSum r * siteWeight r a U y) := by
  have hp : 0 ≤ siteWeight r a U y :=
    mul_nonneg ha (sum_nonneg fun _ _ => (decay_pos ..).le)
  have hs := sum_le_sum_of_subset_of_nonneg (f := decay r x)
    (subset_univ W) (fun z _ _ => (decay_pos ..).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hs.trans (decay_sum hr x)) hp)
    (mul_nonneg (exp_pos _).le (decay_pos ..).le))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun z hz => (siteWeight_move hr.le ha U y z).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp
  rw [decay,decay,← exp_add,← exp_add,exp_le_exp]
  have hh : sep y z + sep x y + sep x z ≤ 4*R := by
    linarith only [hw z hz,hw y hy,sep_tri y x z,sep_symm y x]
  linarith only [mul_le_mul_of_nonneg_left hh hr.le]

end FCI.Box
