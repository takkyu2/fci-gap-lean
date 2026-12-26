module

public import FCI.Reduced

/-!
# The current-current formula at a degenerate zero eigenvalue
-/

@[expose] public section
noncomputable section
open Matrix Real
namespace FCI.Berry
open Box

variable {U : Type*} [Fintype U]
    {H P : Twist → Matrix U U ℂ}

structure Bundle (H P : Twist → Matrix U U ℂ) : Prop where
  hamiltonian : Smooth H
  projection : Smooth P
  kernel : ∀ t, Kernel (H t) (P t)

omit [Fintype U] in
theorem D_zero (d t : Twist) : D d (fun _ => (0 : Matrix U U ℂ)) t = 0 := by
  ext i j : 1
  simp [D]

omit [Fintype U] in
theorem D_neg (A : Twist → Matrix U U ℂ) (d t : Twist) :
    D d (fun x => -A x) t = -D d A t := by
  ext i j : 1
  simp [D,fderiv_fun_neg]

namespace Bundle

variable (h : Bundle H P)
include h

theorem dP (d t : Twist) :
    D d P t * P t + P t * D d P t = D d P t := by
  rw [← D_mul h.projection h.projection,funext fun t => (h.kernel t).idem]

theorem dH (d t : Twist) :
    current H d t * P t = H t * D d P t := by
  have he := D_mul h.hamiltonian h.projection d t
  rw [funext fun t => (h.kernel t).kill,D_zero] at he
  rw [current,Matrix.neg_mul]
  exact neg_eq_of_add_eq_zero_right he.symm

theorem dH' (d t : Twist) :
    P t * current H d t = D d P t * H t := by
  have he := D_mul h.projection h.hamiltonian d t
  rw [funext fun t => (h.kernel t).kill',D_zero] at he
  rw [current,Matrix.mul_neg]
  exact neg_eq_of_add_eq_zero_left he.symm

theorem vanish (d t : Twist) : P t * current H d t * P t = 0 := by
  rw [h.dH',Matrix.mul_assoc,(h.kernel t).kill,Matrix.mul_zero]

variable [DecidableEq U]

theorem excited (d t : Twist) :
    reduced (H t) (P t) * current H d t * P t = D d P t * P t := by
  rw [Matrix.mul_assoc,h.dH,← Matrix.mul_assoc,(h.kernel t).reduced_H,
    Matrix.sub_mul,Matrix.one_mul]
  exact sub_eq_of_eq_add (h.dP d t).symm

theorem excited' (d t : Twist) :
    P t * current H d t * reduced (H t) (P t) = P t * D d P t := by
  rw [h.dH',Matrix.mul_assoc,(h.kernel t).H_reduced,Matrix.mul_sub,Matrix.mul_one]
  exact sub_eq_of_eq_add' (h.dP d t).symm

theorem quadratic (d e t : Twist) :
    P t * (current H d t * reduced (H t) (P t)^2 * current H e t) * P t =
    P t * (D d P t * D e P t) * P t := by
  let R := reduced (H t) (P t)
  calc
    _ = (P t * current H d t * R) * (R * current H e t * P t) := by
      simp only [R,sq,Matrix.mul_assoc]
    _ = _ := by rw [h.excited',h.excited]; simp only [Matrix.mul_assoc]

end Bundle

variable [DecidableEq U]

theorem Bundle.restrict_response (h : Bundle H P) (t : Twist) :
    P t * response H P t * P t =
      P t * (D dx P t * D dy P t - D dy P t * D dx P t) * P t := by
  simp only [response,Matrix.mul_sub,Matrix.sub_mul,h.quadratic]

omit [DecidableEq U] in
theorem trace_supported {p ρ : Matrix U U ℂ} (hl : p * ρ = ρ) (hr : ρ * p = ρ)
    (A : Matrix U U ℂ) : (ρ * (p * A * p)).trace = (ρ * A).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr,trace_mul_cycle,hl]

theorem Bundle.kubo_response (h : Bundle H P) (t : Twist) {ρ : Matrix U U ℂ}
    (hl : P t * ρ = ρ) (hr : ρ * P t = ρ) :
    kubo H P t ρ = (2*(π:ℂ)/Complex.I) *
      (ρ * (D dx P t * D dy P t - D dy P t * D dx P t)).trace := by
  rw [kubo,← trace_supported hl hr,h.restrict_response,trace_supported hl hr]
  push_cast
  rfl

theorem Bundle.equal_current (h : Bundle H P) :
    equalKubo H P = equalHall P := by
  funext t
  have hl : P t * ((1/3:ℂ) • P t) = (1/3:ℂ) • P t := by
    rw [Matrix.mul_smul,(h.kernel t).idem]
  have hr : (1/3:ℂ) • P t * P t = (1/3:ℂ) • P t := by
    rw [Matrix.smul_mul,(h.kernel t).idem]
  rw [equalKubo]
  push_cast
  rw [h.kubo_response t hl hr,Matrix.smul_mul,trace_smul,smul_eq_mul,
    equalHall,curvature]
  push_cast
  ring

end FCI.Berry
