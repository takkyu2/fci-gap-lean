module

public import FCI.Variation

/-!
# Compression of a commutator of two projector variations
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

omit [FiniteDimensional ℂ E]

theorem bracket_change (X Y A B : Obs E) :
    ‖bracket X Y - bracket A B‖ ≤
      2*‖X-A‖*‖Y‖ + 2*‖A‖*‖Y-B‖ := by
  have he : bracket X Y - bracket A B = bracket (X-A) Y + bracket A (Y-B) := by
    rw [bracket_sub,bracket_right]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (bracket_norm ..) (bracket_norm ..))

theorem bracket_compressed (hp : P*P = P) (A B : Obs E) :
    P*bracket (bracket A P) (bracket B P)*P =
      bracket (P*A*P) (P*B*P) - P*bracket A B*P := by
  have he (Z : Obs E) : P*(P*Z) = P*Z := by rw [← mul_assoc,hp]
  simp only [bracket,mul_sub,sub_mul,mul_assoc,hp,he]
  abel

theorem bracket_cancel (hp : P*P = P) (A B : Obs E) (z : ℂ) :
    bracket (P*A*P) (P*B*P) = bracket (P*A*P-z • P) (P*B*P) := by
  have he : bracket (z • P) (P*B*P) = 0 := by
    rw [bracket,smul_mul_assoc,mul_smul_comm,
      ← mul_assoc P (P*B),← mul_assoc P P,hp,mul_assoc (P*B) P P,hp,sub_self]
  rw [bracket_sub,he,sub_zero]

theorem compress_norm (hp : ‖P‖ ≤ 1) (A : Obs E) : ‖P*A*P‖ ≤ ‖A‖ :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
    ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hp)))

theorem curvature_norm (hp : P*P = P) (hn : ‖P‖ ≤ 1)
    (X Y A B : Obs E) (z u : ℂ) :
    ‖P*bracket X Y*P + u • P‖ ≤
      (2*‖X-bracket A P‖*‖Y‖ + 2*‖bracket A P‖*‖Y-bracket B P‖) +
      2*‖P*A*P-z • P‖*‖B‖ + ‖P*bracket A B*P-u • P‖ := by
  let C := bracket (bracket A P) (bracket B P)
  have he : P*bracket X Y*P + u • P =
      (P*(bracket X Y-C)*P + bracket (P*A*P-z • P) (P*B*P)) -
      (P*bracket A B*P-u • P) := by
    rw [← bracket_cancel hp,mul_sub,sub_mul,show P*C*P = _ from bracket_compressed hp A B]
    abel
  rw [he]
  refine (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((compress_norm hn _).trans (bracket_change ..)) ?_)) le_rfl)
  exact (bracket_norm ..).trans (mul_le_mul_of_nonneg_left (compress_norm hn _) (by positivity))

end Resolution
end FCI.Flow
