module

public import FCI.MotionCell

/-!
# Identification of the endpoint with the physical shift modulo a common phase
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
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Screen
variable (a : Site)

def scalarPhase (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (a : Site) :=
  (parity a:ℂ) * chi θ (0 : Cell L H) (loc (cellOf L H a) - a)

theorem scalar_norm : ‖scalarPhase L H θ a‖ = 1 := by
  have hp : ‖(parity a:ℂ)‖ = 1 := by unfold parity; split <;> simp
  rw [scalarPhase,norm_mul,hp]
  simp [chi]

theorem phase_border (p : Index L H) (k : Cell L H) :
    scalarPhase L H θ a * border θ (cellOf L H a) p =
      (parity a:ℂ) * chi θ k (seam p.1 a) := by
  rw [scalarPhase,border,mul_assoc,← chi_add,← seam_phase]
  congr 2
  unfold jumpCell seam land
  abel

omit [NeZero L] [NeZero H] in
theorem single_fold (x y : Cell L H) (i j : Fin 2) :
    between θ θ (fun p => ((parity a:ℂ)*chi θ p (-a)) • proj (momentum θ p)) (x,i) (y,j) =
    (scale L H:ℂ)^2 * ∑ p : Cell L H, chi θ p (-loc x+loc y) *
        ((parity a:ℂ)*chi θ p (-a)*proj (momentum θ p) i j) := by
  let A := fun b c => ((parity a:ℂ)*character a (b,c)) • P b c
  have h (p : Cell L H) : fibre θ A p =
      ((parity a:ℂ)*chi θ p (-a)) • proj (momentum θ p) := by
    change ((parity a:ℂ)*character a (momentum θ p)) • _ = _
    rw [char_at]
    rfl
  have he := fold_entry θ A x y i j
  simp only [fold,funext h,Matrix.smul_apply,smul_eq_mul] at he
  exact he

theorem endpoint (p : Index L H) :
    (travel L H θ (Z a) * lower L H θ) p =
      (scalarPhase L H θ a * border θ (cellOf L H a) p) •
        lower L H θ (shiftCell (cellOf L H a) p) := by
  obtain ⟨x,i⟩ := p
  rw [travel_cell a θ]
  funext ⟨y,j⟩
  rw [single_fold,Pi.smul_apply,smul_eq_mul,shiftCell_at,lower,fold_entry,mul_left_comm
    (scalarPhase .. * _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [phase_border _ _ _ p]
  have h : chi θ p (-loc x+loc y) * chi θ p (-a) =
      chi θ p (seam x a) * chi θ p (-loc (x+cellOf L H a)+loc y) := by
    rw [← chi_add,← chi_add]
    congr 1
    unfold seam land
    abel
  change _ = parity a*chi θ p (seam x a) * (_ * proj (momentum θ p) i j)
  linear_combination (parity a:ℂ)*proj (momentum θ p) i j * h

end Motion
end FCI.Box
