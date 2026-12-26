module

public import FCI.MotionLift

/-!
# Separating scalar normalization from the derivative of translated samples
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable (k : Twist) (u v z w : ℂ)

def raw (k : Twist) (u : ℂ) : Two := Matrix.of fun i j =>
  (c i:ℂ) * c j * (if i = 0 then theta j k.1 k.2 u else
    deriv (theta j k.1 k.2) u - conj u * theta j k.1 k.2 u)

def scaleBy (k : Twist) (u : ℂ) :=
  (frameRad (k+kick u))⁻¹ * (frameRad k)⁻¹ * envelopeAt u

def rawSpeed (k : Twist) (v : ℂ) : Two := Matrix.of fun i j =>
  (c i:ℂ) * c j * (if i = 0 then v * deriv (theta j k.1 k.2) 0 else
    v * deriv (deriv (theta j k.1 k.2)) 0 - conj v * theta j k.1 k.2 0)

theorem relay_eq : relay k u = (scaleBy k u:ℂ) • raw k u := by
  apply Matrix.ext
  intro i j
  have hd := ((entire j k.1 k.2 u).hasDerivAt.const_mul ((frameRad k:ℂ)⁻¹ * c j)).deriv
  change deriv (beam k j) u = _ at hd
  rw [relay,of_apply,read,slide_base,slide_one (beam_section k j).entire,hd,
    Matrix.smul_apply,smul_eq_mul,scaleBy,raw,of_apply,beam]
  push_cast
  split <;> ring

theorem partner_scale (a : ℝ) (A : Two) :
    partner ((a:ℂ) • A) = (a:ℂ) • partner A := by
  rw [partner,partner,adjugate_fin_two,adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply,← starRingEnd_apply]

theorem lift_raw :
    lift k u = (scaleBy k u:ℂ) • (raw k u + partner (raw k u)) := by
  rw [lift,relay_eq,partner_scale,smul_add]

theorem dir_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    HasDerivAt (fun s : ℝ => f (s*v)) (v*deriv f 0) (0:ℝ) := by
  have h := (((hf (((0:ℝ):ℂ)*v)).hasDerivAt).scomp (0:ℝ)
    ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v))
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_zero,one_mul,zero_mul,Function.comp_def,
    smul_eq_mul,Complex.ofReal_one] using! h

theorem raw_deriv (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => raw k (s*v) i j) (rawSpeed k v i j) 0 := by
  have he := dir_zero v _ (entire j k.1 k.2)
  simp only [raw,rawSpeed,of_apply]
  apply HasDerivAt.const_mul
  by_cases h : i = 0
  · simp only [h,ite_true]; exact he
  simp only [h,ite_false]
  have hu := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).star).mul he
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_zero,one_mul,zero_mul,map_zero,zero_add,
    add_zero,Complex.ofReal_one,Complex.star_def] using! (dir_zero v _ (entire j k.1 k.2).deriv).sub hu

end Motion
end FCI.Box
