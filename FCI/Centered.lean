module

public import FCI.Images

/-!
# Local analytic coordinates and unit-modulus winding phases
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

def envelopeAt (x : ℂ) := exp (-‖x‖^2/2)
def carrier (x y : ℂ) :=
  (envelopeAt x:ℂ) * envelopeAt y * Complex.exp (x * conj y)

theorem env_pos (x : ℂ) : 0 < envelopeAt x := exp_pos _

theorem env_complex (x : ℂ) :
    (envelopeAt x:ℂ) = Complex.exp (-((‖x‖^2:ℝ):ℂ)/2) := by
  rw [envelopeAt,Complex.ofReal_exp]
  push_cast
  rfl

theorem shiftAmp_eq (x s : ℂ) :
    shiftAmp x s = (envelopeAt x:ℂ) * Complex.exp (-conj x * s) := by
  rw [shiftAmp,env_complex,← Complex.exp_add]
  congr 1
  ring

theorem carrier_norm (x y : ℂ) : ‖carrier x y‖ = exp (-‖y-x‖^2/2) := by
  rw [carrier,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (env_pos x),abs_of_pos (env_pos y),
    envelopeAt,envelopeAt,Complex.norm_exp,← exp_add,← exp_add]
  rw [Complex.sq_norm (y-x),Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem carrier_self (x : ℂ) : carrier x x = 1 := by
  rw [carrier,env_complex,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.exp_add,← Complex.exp_add,show -((‖x‖^2:ℝ):ℂ)/2 +
      -((‖x‖^2:ℝ):ℂ)/2 + ((‖x‖^2:ℝ):ℂ) = 0 by ring,Complex.exp_zero]

def windPhase (L H : ℕ) (t : Twist) (j : Site) (y : ℂ) :=
  (envelopeAt (y+periods L H j):ℂ) * twistFactor t L H j y / envelopeAt y

def weightImage (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :=
  (envelopeAt x:ℂ) * envelopeAt y * imageTerm L H t j x y

theorem wind_norm (L H : ℕ) (t : Twist) (j : Site) (y : ℂ) :
    ‖windPhase L H t j y‖ = 1 := by
  rw [windPhase,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (env_pos _),abs_of_pos (env_pos _),twist_norm,
    div_eq_iff (env_pos y).ne',one_mul,periods_pos,envelopeAt,envelopeAt,← exp_add]
  congr 1
  ring

theorem weight_lift (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :
    weightImage L H t x y j =
      windPhase L H t j y * carrier x (y+periods L H j) := by
  have hu : conj (windPhase L H t j y) * windPhase L H t j y = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hu.symm ▸ one_ne_zero))
  rw [← mul_assoc _ (windPhase ..),hu,one_mul,weightImage,imageTerm,
    windPhase,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,carrier]
  have hn : conj (twistFactor t L H j y) ≠ 0 := by simpa using twistFactor_ne L H t j y
  have hy := Complex.ofReal_ne_zero.mpr (env_pos y).ne'
  field_simp

theorem weight_norm (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :
    ‖weightImage L H t x y j‖ = exp (-‖y+periods L H j-x‖^2/2) := by
  rw [weight_lift,norm_mul,wind_norm,one_mul,carrier_norm]

theorem weight_origin (L H : ℕ) (t : Twist) (x y : ℂ) :
    weightImage L H t x y 0 = carrier x y := by
  rw [weight_lift,map_zero,add_zero]
  have he : windPhase L H t 0 y = 1 := by
    have h : turn L H 0 = 0 := by ext <;> simp [turn]
    have hn := Complex.ofReal_ne_zero.mpr (env_pos y).ne'
    simp [windPhase,twistFactor,h,parity,hn]
  rw [he,one_mul]

end FCI.Box
