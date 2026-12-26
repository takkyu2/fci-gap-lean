module

public import FCI.MotionBridge

/-!
# Both norm identities for the explicit finite displacement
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

theorem sampling_gram {f g : Fin 2 → ℂ → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) (hg : ∀ j, Differentiable ℂ (g j))
    (he : ∀ z w, (∑ j, f j z * conj (f j w)) = ∑ j, g j z * conj (g j w)) (i m : Fin 2) :
    (∑ j, read k i (f j) * conj (read k m (f j))) =
      ∑ j, read k i (g j) * conj (read k m (g j)) := by
  have h (z : ℂ) : (∑ j, f j z * conj (read k m (f j))) =
      ∑ j, g j z * conj (read k m (g j)) := by
    have ht := congrArg (fun a => conj (read k m a)) (funext (fun w => he w z))
    simp only [read_sum k hf,read_sum k hg,map_sum,map_mul,starRingEnd_self_apply] at ht
    simpa only [mul_comm] using ht
  rw [← read_sum k hf (fun j => conj (read k m (f j))),
    ← read_sum k hg (fun j => conj (read k m (g j)))]
  exact congrArg (read k i) (funext h)

theorem relay_coisometry : relay k u * (relay k u)ᴴ = proj (k+kick u) := by
  let p := k+kick u
  have hp : Projector (proj p) := P_proj ..
  have he (z w : ℂ) :
      (∑ j, slide u (beam k j) z * conj (slide u (beam k j) w)) =
        ∑ j, beam p j z * conj (beam p j w) := by
    rw [beam_gram,move_source,← beam_gram,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [slide,slide,map_mul]
    ring
  refine Eq.trans (b := proj p * (proj p)ᴴ) ?_ (by rw [hp.symm,hp.idem])
  apply Matrix.ext
  intro i j
  have h := sampling_gram p (fun a => slide_diff (beam_section k a).entire u)
    (fun a => (beam_section p a).entire) he i j
  simpa only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,relay,of_apply,
    read_beam] using! h

theorem kick_neg : kick (-u) = -kick u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← kick_add,neg_add_cancel,kick_zero]

theorem opposite : areaPhase (-u) u = 1 := by
  rw [areaPhase,map_neg,neg_mul,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem relay_reverse : relay (k+kick u) (-u) * relay k u = proj k := by
  rw [relay_comp k u (-u) (opposite _),add_neg_cancel,relay_id]

theorem relay_adjoint : (relay k u)ᴴ = relay (k+kick u) (-u) := by
  have hp : (proj k)ᴴ = proj k := (P_proj ..).symm
  have hh := congrArg Matrix.conjTranspose (relay_right k u)
  rw [conjTranspose_mul,hp] at hh
  rw [← hh,← relay_reverse k u,Matrix.mul_assoc,relay_coisometry,relay_right]

theorem relay_isometry : (relay k u)ᴴ * relay k u = proj k := by rw [relay_adjoint,relay_reverse]

end Motion
end FCI.Box
