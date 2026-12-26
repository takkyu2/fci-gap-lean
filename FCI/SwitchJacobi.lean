module

public import FCI.SwitchPair
public import FCI.BandBracket

/-!
# Separating coherence from the even resolvent
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

omit [FiniteDimensional ℂ E] in
theorem derivation (H A B : Obs E) :
    adjointAction H (bracket A B) =
      bracket (adjointAction H A) B + bracket A (adjointAction H B) := by
  simp only [bracket,action,mul_sub,sub_mul,mul_assoc]
  abel

omit [FiniteDimensional ℂ E] in
theorem bracket_scale (A B : Obs E) (z : ℂ) :
    bracket (z • A) B = z • bracket A B := by
  rw [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,bracket]

omit [FiniteDimensional ℂ E] in
theorem bracket_scale' (A B : Obs E) (z : ℂ) :
    bracket A (z • B) = z • bracket A B := by
  rw [bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,bracket]

omit [FiniteDimensional ℂ E] in
theorem shifted_bracket (H A B : Obs E) (η : ℝ) :
    bracket (shift H η A) B + bracket (shift (-H) η B) A =
      Complex.I • adjointAction H (bracket A B) := by
  rw [shift_apply H,shift_minus,bracket_add,bracket_sub,bracket_scale,bracket_scale,
    bracket_scale,bracket_scale,bracket_flip B A,bracket_flip (adjointAction H B) A,
    derivation,smul_add,smul_neg,smul_neg]
  abel

def raw (H A B : Obs E) (η : ℝ) :=
  bracket A (laplace H B η) - bracket B (laplace H A η)

theorem pairing (h : star H = H) (he : 0 < η) (A B : Obs E) :
    raw H A B η = bracket A (laplace H B η + laplace (-H) B η) -
      Complex.I • adjointAction H (bracket (laplace H A η) (laplace (-H) B η)) := by
  rw [← shifted_bracket,shift_laplace h he,shift_laplace (negative h) he,raw,
    bracket_flip A (_+_),bracket_add,bracket_flip (laplace H B η),
    bracket_flip (laplace (-H) B η)]
  abel

include g

theorem even_bracket (he : 0 < η)
    (hx : Commute V.starProjection (B - even H X η)) (A : Obs E) :
    let R := highPass w H A
    let D := bracket (laplace H R η) (laplace (-H) B η)
    V.starProjection * raw H R B η * V.starProjection =
      (2*(η:ℂ)) • (V.starProjection * bracket R X * V.starProjection) -
      Complex.I • (V.starProjection * adjointAction H D * V.starProjection) := by
  have hi := highPass_zero w g A (pair_commutes g.self he g.comm hx)
  rw [bracket_right,bracket_scale',mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    sub_eq_zero] at hi
  dsimp only
  rw [pairing g.self he,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hi]

end FCI.Switch
