module

public import FCI.MeanDriver

/-!
# Additivity and covariance of the finite-time generator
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


section
variable {I : Type*} [Fintype I]

theorem primitive_sum (H : Obs E) (F : I → Obs E) (t : ℝ) :
    primitive H (∑ i, F i) t = ∑ i, primitive H (F i) t := by
  simp only [primitive,orbit,map_sum]
  exact intervalIntegral.integral_finsetSum (f := fun i => orbit H (F i))
    (fun i _ => (orbit_cont ..).intervalIntegrable ..)

theorem smoothen_sum (H : Obs E) (δ : ℝ) (F : I → Obs E) (n : ℕ) :
    smoothen H δ (∑ i, F i) n = ∑ i, smoothen H δ (F i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [smoothen,timeMean,ih,primitive_sum,Finset.smul_sum]

theorem driver_sum (H : Obs E) (δ : ℝ) (F : I → Obs E) (n : ℕ) :
    driver H δ (∑ i, F i) n = ∑ i, driver H δ (F i) n := by
  induction n with
  | zero => simp [driver]
  | succ n ih =>
    have he (G : I → Obs E) (t : ℝ) :
        stepDriver H (∑ i, G i) t = ∑ i, stepDriver H (G i) t := by
      simp only [stepDriver,primitive_sum,intervalIntegral.integral_finsetSum
        (f := fun i => primitive H (G i)) (fun i _ => (primitive_cont ..).intervalIntegrable ..),
        Finset.smul_sum]
    simp only [driver,ih,smoothen_sum,he,sum_add_distrib]

end

variable (hu : U ∈ unitary (Obs E))
include hu

theorem pull_primitive (H A : Obs E) (t : ℝ) :
    pull U (primitive H A t) = primitive (pull U H) (pull U A) t := by
  rw [primitive,← (pull U).intervalIntegral_comp_comm ((orbit_cont ..).intervalIntegrable ..)]
  simp only [pull_orbit hu,primitive]

theorem pull_smoothen (H A : Obs E) (δ : ℝ) (n : ℕ) :
    pull U (smoothen H δ A n) = smoothen (pull U H) δ (pull U A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smoothen,timeMean,← Complex.coe_smul,map_smul,Complex.coe_smul,pull_primitive hu,ih]
    rfl

theorem pull_driver (H A : Obs E) (δ : ℝ) (n : ℕ) :
    pull U (driver H δ A n) = driver (pull U H) δ (pull U A) n := by
  induction n with
  | zero => rw [driver,map_zero,driver]
  | succ n ih =>
    rw [driver,map_add,ih,driver,stepDriver,map_smul,← Complex.coe_smul,map_smul,
      Complex.coe_smul,← (pull U).intervalIntegral_comp_comm ((primitive_cont ..).intervalIntegrable ..)]
    simp only [pull_primitive hu,pull_smoothen hu,stepDriver]

end Resolution
end FCI.Flow
