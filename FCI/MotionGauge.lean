module

public import FCI.MotionSlope

/-!
# The skew part determines the generator without differentiating the gauge choice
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

open scoped ContDiff

def edgeRate (k : Twist) (v : ℂ) :=
  (F k.1 k.2:ℂ)⁻¹ • (rawSpeed k v + partner (rawSpeed k v))

def omega (k : Twist) (v : ℂ) :=
  (2:ℂ)⁻¹ • (edgeRate k v - (edgeRate k v)ᴴ)

theorem scale_start : (scaleBy k 0:ℂ) = (F k.1 k.2:ℂ)⁻¹ := by
  simp [scaleBy,kick_zero,envelopeAt,← frameRad_sq,sq]

theorem raw_start : raw k 0 + partner (raw k 0) = (F k.1 k.2:ℂ) • (1 : Two) := by
  have h := (lift_raw k 0).symm
  rw [lift_zero,scale_start] at h
  exact (inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (positive ..).ne')).mp h

theorem scale_diff : DifferentiableAt ℝ (fun s : ℝ => scaleBy k (s*v)) 0 := by
  have hf : Differentiable ℝ (fun t : Twist => F t.1 t.2) :=
    Complex.reCLM.differentiable.comp (F_smooth.differentiable (by simp))
  have hd : Differentiable ℝ frameRad :=
    hf.sqrt fun x => (positive x.1 x.2).ne'
  have hu : Differentiable ℝ (fun s : ℝ => frameRad (k+kick (s*v))) := by
    simp_rw [kick_scale]
    exact hd.comp (by fun_prop : Differentiable ℝ (fun s : ℝ => k+s • kick v))
  have he : Differentiable ℝ (fun s : ℝ => envelopeAt (s*v)) := by
    simp only [envelopeAt,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
    fun_prop
  exact (((hu.inv fun _ => (sqrt_pos.mpr (positive ..)).ne').mul_const _).mul he) _

theorem speed_form :
    ∃ d : ℝ, Slope (fun s : ℝ => lift k (s*v))
      ((d:ℂ) • (1 : Two) + edgeRate k v) 0 := by
  let a := fun s : ℝ => scaleBy k (s*v)
  have hx : Slope (fun s : ℝ => raw k (s*v)) (rawSpeed k v) 0 := raw_deriv k v
  have hh := hx.add hx.partner_map
  refine ⟨deriv a 0 * F k.1 k.2,fun i j => ?_⟩
  have he := ((scale_diff k v).hasDerivAt.ofReal_comp).mul (hh i j)
  simp only [Complex.ofReal_zero,zero_mul,raw_start,scale_start,Matrix.smul_apply,
    smul_eq_mul,← mul_assoc] at he
  simpa only [lift_raw,edgeRate,a,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,← mul_assoc] using! he

end Motion
end FCI.Box
