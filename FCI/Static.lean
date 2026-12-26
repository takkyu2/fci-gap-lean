module

public import FCI.Frequency

/-!
# Cancellation of the static current, including the changing observable
-/

@[expose] public section
noncomputable section
open Matrix
namespace FCI.Berry
open Box

variable {U : Type*} [Fintype U]
    {H P : Twist → Matrix U U ℂ}

theorem Bundle.current_smooth (h : Bundle H P) (d : Twist) :
    Smooth (current H d) := fun i j => (h.hamiltonian.deriv d i j).neg

theorem Bundle.stationary (h : Bundle H P) (d e t : Twist) :
    D e P t * current H d t * P t + P t * D e (current H d) t * P t +
    P t * current H d t * D e P t = 0 := by
  have hh := D_mul (h.projection.mul (h.current_smooth d)) h.projection e t
  rw [funext (h.vanish d),D_zero,D_mul h.projection (h.current_smooth d),Matrix.add_mul] at hh
  exact hh.symm

variable [DecidableEq U]

def staticPart (H P : Twist → Matrix U U ℂ) (d e t : Twist) :=
  P t * current H d t * (reduced (H t) (P t) * (current H e t * P t))

theorem Bundle.static_cancel (h : Bundle H P) (d e t : Twist) :
    P t * D e (current H d) t * P t + staticPart H P d e t + staticPart H P e d t = 0 := by
  have he := congrArg (fun A => P t * A * P t) (h.stationary d e t)
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at he
  have h₁ : staticPart H P d e t = P t * (P t * current H d t * D e P t) * P t := by
    rw [staticPart,← Matrix.mul_assoc (reduced _ _),h.excited,
      ← Matrix.mul_assoc (P t) _ (D e P t),← Matrix.mul_assoc (P t) (P t),(h.kernel t).idem,
      Matrix.mul_assoc (P t * current _ _ _)]
  have h₂ : staticPart H P e d t = P t * (D e P t * current H d t * P t) * P t := by
    rw [staticPart,← Matrix.mul_assoc _ (reduced _ _),h.excited']
    simp only [Matrix.mul_assoc,(h.kernel t).idem]
  have h₃ : P t * (P t * D e (current H d) t * P t) * P t =
      P t * D e (current H d) t * P t := by
    rw [← Matrix.mul_assoc (P t) _ (P t),← Matrix.mul_assoc (P t) (P t),
      (h.kernel t).idem,Matrix.mul_assoc _ (P t),(h.kernel t).idem]
  rw [h₃] at he
  rw [h₁,h₂,add_comm,← add_assoc]
  exact he

def regularPart (H P : Twist → Matrix U U ℂ) (d e t : Twist) (η : ℝ) :=
  P t * current H d t * (regular (H t) (P t) η * (reduced (H t) (P t) * (current H e t * P t)))

theorem Bundle.switched (h : Bundle H P) (d e t : Twist) {η : ℝ} (hn : η ≠ 0)
    (hi : IsUnit (shift (H t + P t) η).det) :
    switchedPart H P d e t η = staticPart H P d e t +
      (Complex.I*(η:ℂ)) • regularPart H P d e t η := by
  have he : P t * (current H e t * P t) = 0 := by rw [← Matrix.mul_assoc,h.vanish]
  rw [switchedPart,(h.kernel t).resolvent hn hi he,Matrix.mul_add,Matrix.mul_smul]
  rfl

def lag (H P : Twist → Matrix U U ℂ) (t : Twist) (η : ℝ) :=
  regularPart H P dx dy t η - regularPart H P dy dx t (-η)

theorem Bundle.cancel (h : Bundle H P) (t : Twist) {η : ℝ} (hn : η ≠ 0)
    (hp : IsUnit (shift (H t + P t) η).det) (hm : IsUnit (shift (H t + P t) (-η)).det) :
    change H P t η = (Complex.I*(η:ℂ)) • lag H P t η := by
  rw [change,h.switched _ _ t hn hp,h.switched _ _ t (neg_ne_zero.mpr hn) hm,
    Complex.ofReal_neg,mul_neg,neg_smul,lag,smul_sub]
  have he := h.static_cancel dx dy t
  rw [← add_assoc _ (staticPart H P dx dy t),add_add_add_comm,he,zero_add,sub_eq_add_neg]

theorem lag_zero (H P : Twist → Matrix U U ℂ) (t : Twist) :
    lag H P t 0 = P t * response H P t * P t := by
  simp only [lag,regularPart,neg_zero,regular_zero,response,sq,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_assoc]

end FCI.Berry
