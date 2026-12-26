module

public import FCI.Ramp

/-!
# A symmetry of both endpoints is preserved exactly along the flow
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable {Q W : Obs E} {G : ℝ → Obs E} {C : ℝ}
open Filtering

omit [FiniteDimensional ℂ E] in
theorem commutes_iff (Q X : Obs E) : Commute Q X ↔ adjointAction Q X = 0 := by
  rw [action,sub_eq_zero]
  rfl

theorem Driven.commutes (h : Driven G C) (he : ∀ s, Commute Q (G s)) (s : ℝ) :
    Commute Q (ordered G s) := by
  have hd (t : ℝ) : HasDerivAt (fun u => pull (ordered G u) Q) 0 t := by
    simpa only [(he t).eq,sub_self,add_zero,map_zero] using!
      h.pull_deriv (hasDerivAt_const t Q)
  have hi : pull (ordered G s) Q = Q := by
    simpa only [h.init,pull_one] using is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  change Q * ordered G s = ordered G s * Q
  conv_rhs => rw [← hi,pull_apply,← mul_assoc,← mul_assoc,
    show ordered G s * star (ordered G s) = 1 from (h.unit s).2,one_mul]

variable {Δ : ℝ} (b : Window Δ)
variable (hq : star Q = Q) (h : star H = H) (hh : Commute Q H)
include hq h hh

theorem orbit_commutes (ha : Commute Q A) (t : ℝ) : Commute Q (orbit H A t) := by
  have he : Commute Q (evolve (Complex.I • H) t) :=
    ((hh.smul_right Complex.I).smul_right t).exp_right
  rw [orbit_eq h]
  exact (he.mul_right ha).mul_right (Commute.star_right (by rw [hq]; exact he))

theorem primitive_commutes (ha : Commute Q A) (t : ℝ) : Commute Q (primitive H A t) := by
  rw [commutes_iff,primitive,← (adjointAction Q).intervalIntegral_comp_comm
    ((orbit_cont H A).intervalIntegrable ..)]
  simp only [fun s => (commutes_iff ..).mp (orbit_commutes hq h hh ha s),
    intervalIntegral.integral_zero]

theorem transport_commutes (ha : Commute Q A) : Commute Q (transport b H A) := by
  apply Commute.smul_right
  rw [commutes_iff,average,← (adjointAction Q).integral_comp_comm (primitive_int b h A)]
  simp only [← Complex.coe_smul,map_smul,
    fun t => (commutes_iff ..).mp (primitive_commutes hq h hh ha t),smul_zero,integral_zero]

theorem track_commutes (w : star W = W) (hw : Commute Q W) (s : ℝ) :
    Commute Q (track b H W s) :=
  (drive_driven b h w).commutes (fun t => transport_commutes b hq (ramp_self h w t)
    (hh.add_right (hw.smul_right t)) hw) s

end FCI.Flow
