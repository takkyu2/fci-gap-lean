module

public import FCI.MeanDriver

/-!
# The linearized projector equations and their off-diagonal restriction
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {P X Y D : Obs E}

def bracket (A B : Obs E) := A*B-B*A

omit [FiniteDimensional ℂ E] in
theorem bracket_norm (A B : Obs E) : ‖bracket A B‖ ≤ 2*‖A‖*‖B‖ :=
  (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))

omit [FiniteDimensional ℂ E] in
theorem bracket_add (A B K : Obs E) :
    bracket (A+B) K = bracket A K + bracket B K := by
  simp only [bracket,add_mul,mul_add]
  abel

omit [FiniteDimensional ℂ E] in
theorem bracket_sub (A B K : Obs E) :
    bracket (A-B) K = bracket A K - bracket B K := by
  simp only [bracket,sub_mul,mul_sub]
  abel

omit [FiniteDimensional ℂ E] in
theorem bracket_right (A B K : Obs E) :
    bracket A (B-K) = bracket A B - bracket A K := by
  simp only [bracket,sub_mul,mul_sub]
  abel

omit [FiniteDimensional ℂ E] in
theorem bracket_flip (A B : Obs E) : bracket A B = -bracket B A := by
  rw [bracket,bracket,neg_sub]

omit [FiniteDimensional ℂ E] in
theorem bracket_deriv (h : Commute P H) (A : Obs E) :
    adjointAction H (bracket A P) = bracket (adjointAction H A) P := by
  simp only [action,bracket,mul_sub,sub_mul,mul_assoc,h.eq]
  rw [← mul_assoc P H,h.eq,mul_assoc]
  abel

theorem bracket_self (hp : star P = P) (ha : star A = -A) :
    star (bracket A P) = bracket A P := by
  rw [bracket,star_sub,star_mul,star_mul,hp,ha,mul_neg,neg_mul,neg_sub_neg]

omit [FiniteDimensional ℂ E] in
theorem bracket_tangent (hp : P*P = P) (A : Obs E) :
    bracket A P * P + P * bracket A P = bracket A P := by
  rw [bracket,sub_mul,mul_sub,mul_assoc,hp,← mul_assoc P P,hp,mul_assoc]
  abel

structure Variation (H P A X : Obs E) : Prop where
  self : star A = A
  symm : star X = X
  tangent : X*P + P*X = X
  equation : adjointAction H X = -bracket A P

theorem Variation.subtract (h : Variation H P A X) (hp : P*P = P)
    (hp' : star P = P) (hh : star H = H) (hc : Commute P H) (hk : star K = -K) :
    Variation H P (A+adjointAction H K) (X-bracket K P) := by
  refine ⟨?_,by rw [star_sub,h.symm,bracket_self hp' hk],?_,?_⟩
  · rw [star_add,h.self,action,star_sub,star_mul,star_mul,hk,hh,neg_mul,mul_neg,neg_sub_neg]
  · rw [sub_mul,mul_sub,sub_add_sub_comm,h.tangent,bracket_tangent hp]
  rw [map_sub,h.equation,bracket_deriv hc,bracket_add]
  abel

end Resolution
end FCI.Flow
