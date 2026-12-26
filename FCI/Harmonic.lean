module

public import FCI.Chern

/-!
# Exponential Fourier moments on the cell lattice

The sign is the one in the two-orbital Bloch symbol. The distance is
the physical taxicab distance, not the auxiliary Euclidean distance.
-/

@[expose] public section
noncomputable section
open Real
open scoped ContDiff
namespace FCI.Harmonic
open Box _root_.FCI.Frame

def radius (z : Site) := z.1.natAbs + z.2.natAbs

theorem radius_neg (z : Site) : radius (-z) = radius z := by simp [radius]
theorem radius_zero : radius 0 = 0 := rfl

theorem radius_tri (z w : Site) : radius (z+w) ≤ radius z + radius w := by
  simp only [radius,Prod.fst_add,Prod.snd_add]
  have hx := Int.natAbs_add_le z.1 w.1
  have hy := Int.natAbs_add_le z.2 w.2
  omega

def weight (r : ℝ) (z : Site) := exp (r * radius z)
theorem weight_pos (r : ℝ) (z : Site) : 0 < weight r z := exp_pos _
theorem weight_one {r : ℝ} (hr : 0 ≤ r) (z : Site) : 1 ≤ weight r z :=
  one_le_exp_iff.mpr (by positivity)
theorem weight_submul {r : ℝ} (hr : 0 ≤ r) (z w : Site) :
    weight r (z+w) ≤ weight r z * weight r w := by
  simp only [weight,← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast radius_tri z w) hr

def linear (z : Site) : Twist →L[ℝ] ℂ :=
  (-Complex.I) • ((z.1:ℂ) • Berry.fstC + (z.2:ℂ) • Berry.sndC)

theorem linear_apply (z : Site) (t : Twist) :
    linear z t = -(((z.1:ℝ)*t.1+(z.2:ℝ)*t.2:ℝ):ℂ) * Complex.I := by
  simp [linear,Berry.fstC,Berry.sndC]
  ring

theorem linear_bound (z : Site) (t : Twist) :
    ‖linear z t‖ ≤ (radius z:ℝ) * ‖t‖ := by
  rw [linear_apply,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
    radius,Nat.cast_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have he (i : ℤ) : ‖(i:ℝ)‖ = (i.natAbs:ℝ) := by
    rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [he,he]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity))

def character (z : Site) (t : Twist) := Complex.exp (linear z t)

theorem unit (z : Site) (t : Twist) : ‖character z t‖ = 1 := by
  rw [character,linear_apply,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

theorem character_add (z w : Site) (t : Twist) :
    character (z+w) t = character z t * character w t := by
  unfold character
  rw [← Complex.exp_add,linear_apply,linear_apply,linear_apply]
  congr 1
  simp
  ring

theorem character_zero (t : Twist) : character 0 t = 1 := by simp [character,linear_apply]

theorem character_smooth (z : Site) : ContDiff ℝ ∞ (character z) :=
  (linear z).contDiff.cexp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

theorem character_deriv (z : Site) (a : E) (t : Twist) :
    HasFDerivAt (fun t => character z t • a)
      (character z t • (linear z).smulRight a) t := by
  have he := ((linear z).hasFDerivAt (x := t)).cexp.smul_const a
  rw [show character z t • (linear z).smulRight a =
      (Complex.exp (linear z t) • linear z).smulRight a by
    apply ContinuousLinearMap.ext
    intro v
    simp only [character,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      smul_eq_mul,mul_smul]]
  exact he

theorem derivative_bound (z : Site) (a : E) :
    ‖(linear z).smulRight a‖ ≤ (radius z:ℝ) * ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (linear_bound z v) (norm_nonneg _)

def Moments {T : Type*} [Norm T] (a : Site → T) :=
  ∀ k : ℕ, Summable (fun z => (radius z:ℝ)^k * ‖a z‖)

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem moments_of_exp {r : ℝ} (hr : 0 < r) {a : Site → E}
    (ha : Summable (fun z => weight r z * ‖a z‖)) : Moments a := by
  intro k
  apply (ha.mul_left ((k.factorial:ℝ) / r^k)).of_nonneg_of_le (fun z => by positivity)
  intro z
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [weight,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (r^k),
    ← mul_pow,mul_comm (k.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) k)

theorem Moments.next {a : Site → E} (ha : Moments a) :
    Moments (fun z => (linear z).smulRight (a z)) := by
  intro k
  apply (ha (k+1)).of_nonneg_of_le (fun z => by positivity)
  intro z
  rw [pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (derivative_bound _ _) (by positivity)

theorem Moments.abs {T : Type*} [Norm T] {a : Site → T} (ha : Moments a) :
    Summable (fun z => ‖a z‖) := by simpa using ha 0

variable [CompleteSpace E]

theorem smooth_series (n : ℕ) {a : Site → E} (ha : Moments a) :
    ContDiff ℝ n (fun t => ∑' z, character z t • a z) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    refine continuous_tsum (f := fun z t => character z t • a z)
      (fun z => (character_smooth z).continuous.smul continuous_const) ha.abs ?_
    intro z t
    rw [norm_smul,unit,one_mul]
  | succ n ih =>
    let b := fun z => (linear z).smulRight (a z)
    have h0 : Summable fun z => character z 0 • a z :=
      ha.abs.of_norm_bounded fun z => by rw [norm_smul,unit,one_mul]
    have he (t : Twist) : HasFDerivAt (fun x => ∑' z, character z x • a z)
        (∑' z, character z t • b z) t :=
      hasFDerivAt_tsum (f := fun z x => character z x • a z)
        (f' := fun z x => character z x • b z)
        ha.next.abs (fun z => character_deriv z (a z))
        (fun z x => by rw [norm_smul,unit,one_mul]) h0 t
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun t => (he t).differentiableAt,by simp,?_⟩
    rw [funext fun t => (he t).fderiv]
    exact ih ha.next

end FCI.Harmonic
