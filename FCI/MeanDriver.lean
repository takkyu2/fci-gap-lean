module

public import FCI.IteratedMean

/-!
# A compact time window for the inverse commutator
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


def stepDriver (H A : Obs E) (t : ℝ) :=
  Complex.I • (t⁻¹:ℝ) • (∫ s in (0:ℝ)..t, primitive H A s)

theorem stepDriver_skew (hh : star H = H) (ha : star A = A) (t : ℝ) :
    star (stepDriver H A t) = -stepDriver H A t := by
  apply imaginary
  rw [star_smul,star_trivial]
  congr 1
  refine ((realStar (E := E)).intervalIntegral_comp_comm
    ((primitive_cont H A).intervalIntegrable (μ := volume) 0 t)).symm.trans ?_
  simp only [realStar_apply,primitive_star hh ha]

theorem stepDriver_comm (H A : Obs E) (ht : 0 < t) :
    adjointAction H (stepDriver H A t) = timeMean H A t - A := by
  have he (s) : Complex.I • adjointAction H (primitive H A s) = orbit H A s - A := by
    rw [← map_smul,primitive_comm]
  rw [stepDriver,map_smul,← Complex.coe_smul,map_smul,Complex.coe_smul,smul_comm Complex.I,
    ← (adjointAction H).intervalIntegral_comp_comm ((primitive_cont ..).intervalIntegrable ..),
    ← intervalIntegral.integral_smul]
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((orbit_cont ..).intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_sub,
    inv_smul_smul₀ ht.ne']
  rfl

theorem stepDriver_norm (hh : star H = H) (A : Obs E) (ht : 0 < t) :
    ‖stepDriver H A t‖ ≤ t*‖A‖ := by
  have he (u : ℝ) (hu : u ∈ Set.uIoc 0 t) : ‖primitive H A u‖ ≤ ‖A‖*t := by
    rw [Set.uIoc_of_le ht.le] at hu
    exact (primitive_norm hh _ u).trans
      (mul_le_mul_of_nonneg_left ((abs_of_pos hu.1).le.trans hu.2) (norm_nonneg _))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [sub_zero,abs_of_pos ht] at hi
  rw [stepDriver,norm_smul,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht).le).trans_eq (by field_simp)

def driver (H : Obs E) (δ : ℝ) (A : Obs E) : ℕ → Obs E
  | 0 => 0
  | n+1 => driver H δ A n + stepDriver H (smoothen H δ A n) (duration δ)

theorem driver_skew (hh : star H = H) (ha : star A = A) (δ : ℝ) (n : ℕ) :
    star (driver H δ A n) = -driver H δ A n := by
  induction n with
  | zero => simp [driver]
  | succ n ih =>
    rw [driver,star_add,ih,stepDriver_skew hh (smoothen_self hh ha δ n),neg_add]

theorem driver_comm (hd : 0 < δ) (H A : Obs E) (n : ℕ) :
    adjointAction H (driver H δ A n) = smoothen H δ A n - A := by
  induction n with
  | zero => rw [driver,map_zero,smoothen,sub_self]
  | succ n ih =>
    rw [driver,map_add,ih,stepDriver_comm H _ (duration_pos hd),smoothen]
    abel

theorem driver_norm (hh : star H = H) (hd : 0 < δ) (A : Obs E) (n : ℕ) :
    ‖driver H δ A n‖ ≤ n*duration δ*‖A‖ := by
  induction n with
  | zero => simp [driver]
  | succ n ih =>
    have ht := duration_pos hd
    rw [driver,Nat.cast_succ,add_mul,one_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add ih ((stepDriver_norm hh _ ht).trans
      (mul_le_mul_of_nonneg_left (smoothen_norm hh hd _ _) ht.le)))

end Resolution
end FCI.Flow
