module

public import FCI.SpectralFilter
public import FCI.UnitaryPath

/-!
# Pullback by a unitary and covariance of the filter
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

def pull (U : Obs E) : Channel E := sandwich (star U) U

theorem pull_apply (U A : Obs E) : pull U A = star U * A * U := sandwich_apply ..

theorem pull_one (A : Obs E) : pull 1 A = A := by rw [pull_apply,star_one,one_mul,mul_one]

theorem pull_mul (hu : U ∈ unitary (Obs E)) (A B : Obs E) :
    pull U (A*B) = pull U A * pull U B := by
  rw [pull_apply,pull_apply,pull_apply,← mul_assoc,← mul_assoc,
    mul_assoc (star U * A) U,← mul_assoc U,show U*star U = 1 from hu.2,one_mul]

theorem pull_star (U A : Obs E) : star (pull U A) = pull U (star A) := by
  rw [pull_apply,pull_apply,star_mul,star_mul,star_star,mul_assoc]

theorem pull_norm (hu : U ∈ unitary (Obs E)) (A : Obs E) :
    ‖pull U A‖ ≤ ‖A‖ := by
  rw [pull_apply]
  simpa only [star_star] using unit_prod (unit_star hu) A

theorem pull_conjugate (hu : U ∈ unitary (Obs E)) (A : Obs E) :
    pull (star U) (pull U A) = A := by
  rw [pull_apply,pull_apply,star_star,← mul_assoc,← mul_assoc,
    show U*star U = 1 from hu.2,one_mul,mul_assoc,show U*star U = 1 from hu.2,mul_one]

theorem pull_generator (hu : U ∈ unitary (Obs E)) (H A : Obs E) :
    pull U (generator H A) = generator (pull U H) (pull U A) := by
  simp only [generator,action,map_sub,pull_mul hu,map_smul]

theorem pull_orbit (hu : U ∈ unitary (Obs E)) (H A : Obs E) (t : ℝ) :
    pull U (orbit H A t) = orbit (pull U H) (pull U A) t := by
  have hd (s : ℝ) : HasDerivAt (fun u => pull U (orbit H A u))
      (generator (pull U H) (pull U (orbit H A s))) s := by
    rw [← pull_generator hu]
    exact ((pull U).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (orbit_deriv H A s)
  have he (s : ℝ) : HasDerivAt
      (fun r => evolve (generator (pull U H)) (t-r) (pull U (orbit H A r))) 0 s := by
    simpa only [sub_self,map_zero] using! duhamel (generator (pull U H)) t (hd s)
  simpa only [sub_self,sub_zero,evolve_zero,one_apply_eq_self,orbit_zero] using!
    is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt) (fun s => (he s).deriv) t 0

theorem pull_filtered {Δ : ℝ} (b : Filtering.Window Δ) (hu : U ∈ unitary (Obs E))
    (h : star H = H) (A : Obs E) :
    pull U (filtered b H A) = filtered b (pull U H) (pull U A) := by
  rw [filtered,average,← (pull U).integral_comp_comm (orbit_int b h A)]
  simp only [filtered,average,← Complex.coe_smul,map_smul,pull_orbit hu]

variable {C : ℝ} {G : ℝ → Obs E} {X : ℝ → Obs E}

theorem Driven.pull_deriv (h : Driven G C) (hx : HasDerivAt X A s) :
    HasDerivAt (fun u => pull (ordered G u) (X u))
      (pull (ordered G s) (A + (X s * G s - G s * X s))) s := by
  have he := (((h.deriv s).star.mul hx).mul (h.deriv s))
  convert he using 1
  · exact funext fun u => pull_apply ..
  simp only [Pi.mul_def,pull_apply,star_mul,h.skew,mul_neg,neg_mul,mul_assoc,
    add_mul,mul_add,sub_mul,mul_sub]
  abel

end FCI.Flow
