module

public import FCI.BandRetention

/-!
# Iterating one fixed aperture keeps the light cone linear in the number of steps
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


def smoothen (H : Obs E) (δ : ℝ) (A : Obs E) : ℕ → Obs E
  | 0 => A
  | n+1 => timeMean H (smoothen H δ A n) (duration δ)

theorem smoothen_norm (hh : star H = H) (hd : 0 < δ) (A : Obs E) (n : ℕ) :
    ‖smoothen H δ A n‖ ≤ ‖A‖ := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => exact (timeMean_norm hh (duration_pos hd) _).trans ih

theorem smoothen_self (hh : star H = H) (ha : star A = A) (δ : ℝ) (n : ℕ) :
    star (smoothen H δ A n) = smoothen H δ A n := by
  induction n with
  | zero => exact ha
  | succ _ ih => exact timeMean_self hh ih _

namespace Gap
variable (h : Gap V H c η δ)
include h

theorem suppressed (A : Obs E) (n : ℕ) :
    4^n * ‖leak V (smoothen H δ A n)‖ ≤ ‖A‖ := by
  induction n with
  | zero => rw [smoothen,pow_zero,one_mul]; exact leak_norm ..
  | succ n ih =>
    rw [pow_succ,mul_assoc,smoothen]
    exact (mul_le_mul_of_nonneg_left (h.shrink _) (by positivity)).trans ih

theorem recover (A : Obs E) (a : ℝ) (n : ℕ) :
    ‖block V A a‖ ≤ 2^n * ‖block V (smoothen H δ A n) a‖ := by
  induction n with
  | zero => rw [smoothen,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ,mul_assoc,smoothen]
    exact ih.trans (mul_le_mul_of_nonneg_left (h.retain _ a) (by positivity))

end Gap

theorem orbit_add (H A : Obs E) (s t : ℝ) :
    orbit H A (s+t) = orbit H (orbit H A t) s := by
  rw [orbit,evolve_comp,mul_apply_eq_comp]
  rfl

theorem orbit_mean (H A : Obs E) (s t : ℝ) :
    orbit H (timeMean H A t) s = timeMean H (orbit H A s) t := by
  let F := evolve (generator H) s
  have hi := F.intervalIntegral_comp_comm ((orbit_cont H A).intervalIntegrable (μ := volume) 0 t)
  have he (u) : F (orbit H A u) = orbit H (orbit H A s) u := by
    change orbit H (orbit H A u) s = _
    rw [← orbit_add,add_comm,orbit_add]
  simp only [he] at hi
  change F _ = _
  rw [timeMean,← Complex.coe_smul,map_smul,Complex.coe_smul,timeMean]
  exact congrArg ((t⁻¹:ℝ) • ·) hi.symm

end Resolution
end FCI.Flow
