module

public import FCI.MotionGauge

/-!
# The angular velocity at every point along a line of displacements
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

theorem omega_skew : (omega k v)ᴴ = -omega k v := by
  rw [omega,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
    ← smul_neg,neg_sub]
  simp

theorem at_zero : Slope (fun s : ℝ => lift k (s*v)) (omega k v) 0 := by
  obtain ⟨d,hd⟩ := speed_form k v
  let X := (d:ℂ) • (1 : Two) + edgeRate k v
  have he : Xᴴ = -X := hd.skew (by simp [lift_zero]) (fun _ => lift_isometry ..)
  have ha : (edgeRate k v - (edgeRate k v)ᴴ) = X - Xᴴ := by
    unfold X
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_one,Complex.star_def,Complex.conj_ofReal]
    abel
  rw [omega,ha,he,sub_neg_eq_add,← two_smul ℂ X,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact hd

theorem collinear (s t : ℝ) : areaPhase (s*v) (t*v) = 1 := by
  rw [areaPhase,map_mul,Complex.conj_ofReal,
    show (s:ℂ)*conj v*(t*v) = s*t*(conj v*v) by ring,
    Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.ofReal_im,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem velocity (s : ℝ) : Slope (fun t : ℝ => lift k (t*v))
    (omega (k+kick (s*v)) v * lift k (s*v)) s := by
  have h := (at_zero (k+kick (s*v)) v).right (lift k (s*v))
  intro i j
  have hh : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id' s).sub_const _
  have hh' := h i j
  have ha := (show HasDerivAt _ _ (s-s) from by simpa only [sub_self] using hh' :
    HasDerivAt (fun t : ℝ => (lift (k+kick (s*v)) (t*v)*lift k (s*v)) i j)
      ((omega (k+kick (s*v)) v * lift k (s*v)) i j) (s-s))
  have he (t : ℝ) : lift (k+kick (s*v)) ((t-s:ℝ)*v) * lift k (s*v) = lift k (t*v) := by
    rw [lift_comp _ _ _ (collinear ..),Complex.ofReal_sub,
      show (s:ℂ)*v+((t:ℂ)-s)*v = (t:ℂ)*v by ring]
  simpa only [Function.comp_def,he,one_smul] using! ha.scomp (h := fun t : ℝ => t-s) s hh

end Motion
end FCI.Box
