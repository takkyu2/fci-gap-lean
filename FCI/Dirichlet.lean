module

public import FCI.Radial

/-!
# Mixed Dirichlet energies of two radial cutoffs

The larger extent only enters through its Lipschitz constant.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {r R S : ℝ}

def moment (r : ℝ) := (1+2/(r/2))^2 * volumeSum (r/2)

theorem moment_nn (r : ℝ) : 0 ≤ moment r := mul_nonneg (sq_nonneg _) (volumeSum_pos _)

theorem second (hr : 0 < r) (x : Cell L H) :
    ∑ y, decay r x y * sep x y ^ 2 ≤ moment r := by
  let P : Envelope := ⟨r/2,1,half_pos hr,le_rfl⟩
  have he (y : Cell L H) : decay r x y * sep x y ^ 2 ≤
      (1+2/P.r)^2 * decay P.r x y := by
    have h₁ : sep x y * decay P.r x y ≤ (1+2/P.r)*decay (P.r/2) x y :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (decay_pos ..).le) (P.edge x y)
    have h₂ := pow_le_pow_left₀ (mul_nonneg (sep_nn x y) (decay_pos ..).le) h₁ 2
    have eq (t : ℝ) : decay (t/2) x y ^ 2 = decay t x y := by
      rw [sq,decay,← exp_add,decay]
      congr 1
      ring
    rw [mul_pow,mul_pow,eq r,eq P.r] at h₂
    rw [mul_comm]
    exact h₂
  apply (sum_le_sum (s := univ) fun y _ => he y).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_sum P.pos _) (sq_nonneg _)

def cross (r : ℝ) (f g : Cell L H → ℝ) :=
  ∑ x, ∑ y, decay r x y * ((f x-f y)*(g x-g y))

theorem cross_symm (r : ℝ) (f g : Cell L H → ℝ) : cross r f g = cross r g f := by
  unfold cross
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (f x-f y)]

theorem ramp_cross (u : Cell L H) (hr : 0 < r) (hR : 1 ≤ R) (hS : 0 < S) :
    cross r (ramp u R) (ramp u S) ≤ 392 * moment r * (R/S) := by
  have hp := zero_lt_one.trans_le hR
  let I := inside u (2*R)
  let a := fun x y => if x ∈ I then decay r x y * sep x y ^ 2 / (R*S) else 0
  have ha (x y) : 0 ≤ a x y := by
    dsimp only [a]; split
    · have := decay_pos r x y
      positivity
    · exact le_rfl
  have hs : ∑ x, ∑ y, a x y ≤ (49*(2*R)^2)*(moment r/(R*S)) := by
    have he (x) : (∑ y, a x y) ≤ if x ∈ I then moment r/(R*S) else 0 := by
      by_cases hx : x ∈ I
      · simp only [a,hx,ite_true,← sum_div]
        exact div_le_div_of_nonneg_right (second hr x) (by positivity)
      · simp [a,hx]
    apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
    rw [← sum_filter,show univ.filter (· ∈ I) = I by ext; simp,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (inside_card u (by linarith : 1 ≤ 2*R))
      (div_nonneg (moment_nn _) (by positivity))
  have he (x y : Cell L H) :
      decay r x y * ((ramp u R x-ramp u R y)*(ramp u S x-ramp u S y)) ≤ a x y + a y x := by
    have ht : decay r x y * ((ramp u R x-ramp u R y)*(ramp u S x-ramp u S y)) ≤
        decay r x y * sep x y ^ 2 / (R*S) := by
      rw [mul_div_assoc,sq,← div_mul_div_comm]
      apply mul_le_mul_of_nonneg_left _ (decay_pos ..).le
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (ramp_lip _ _ _ hp) (ramp_lip _ _ _ hS) (abs_nonneg _)
        (div_nonneg (sep_nn ..) hp.le)
    by_cases hx : x ∈ I
    · exact ht.trans (le_add_of_le_of_nonneg (by simp [a,hx]) (ha y x))
    by_cases hy : y ∈ I
    · exact ht.trans (le_add_of_nonneg_of_le (ha x y) (by simp [a,hy,decay,sep_symm y x]))
    rw [ramp_off hp hx,ramp_off hp hy,sub_zero,zero_mul,mul_zero]
    exact add_nonneg (ha ..) (ha ..)
  apply (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => he x y).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => a y x)]
  exact (add_le_add hs hs).trans (le_of_eq (by field_simp; ring))

end FCI.Box.Screen
