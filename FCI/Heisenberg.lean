module

public import FCI.Conjugation
public import FCI.TimeFilter

/-!
# Time evolution and matrix entries at angular frequencies
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering

def generator (H : Obs E) := adjointAction (Complex.I • H)

def orbit (H A : Obs E) (t : ℝ) := evolve (generator H) t A

theorem imaginary (h : star H = H) : star (Complex.I • H) = -(Complex.I • H) := by
  rw [star_smul,Complex.star_def,Complex.conj_I,h,neg_smul]

theorem orbit_eq (h : star H = H) (A : Obs E) (t : ℝ) :
    orbit H A t = evolve (Complex.I • H) t * A * star (evolve (Complex.I • H) t) :=
  action_eq (imaginary h) t A

theorem orbit_norm (h : star H = H) (A : Obs E) (t : ℝ) : ‖orbit H A t‖ ≤ ‖A‖ := by
  rw [orbit_eq h]
  exact unit_prod (evolve_unit (imaginary h) t) A

theorem orbit_star (h : star H = H) (ha : star A = A) (t : ℝ) :
    star (orbit H A t) = orbit H A t := by
  rw [orbit_eq h,star_mul,star_mul,star_star,ha,mul_assoc]

omit [FiniteDimensional ℂ E] in
theorem orbit_zero (H A : Obs E) : orbit H A 0 = A := by
  rw [orbit,evolve_zero,one_apply_eq_self]

theorem orbit_deriv (H A : Obs E) (t : ℝ) :
    HasDerivAt (orbit H A) (generator H (orbit H A t)) t :=
  evolve_time' (generator H) A t

theorem orbit_cont (H A : Obs E) : Continuous (orbit H A) :=
  continuous_iff_continuousAt.mpr fun t => (orbit_deriv H A t).continuousAt

theorem wave_deriv (ω t : ℝ) :
    HasDerivAt (wave ω) ((ω:ℂ)*Complex.I*wave ω t) t := by
  unfold wave
  simpa only [mul_one,mul_comm] using!
    ((((hasDerivAt_id' t).const_mul ω).ofReal_comp).mul_const Complex.I).cexp

variable {u v : E} {α β : ℝ}

theorem matrix_deriv (h : star H = H) (hu : H u = (α:ℂ) • u)
    (hv : H v = (β:ℂ) • v) (A : Obs E) (t : ℝ) :
    HasDerivAt (fun s => ⟪u,orbit H A s v⟫_ℂ)
      (((α-β:ℝ):ℂ)*Complex.I*⟪u,orbit H A t v⟫_ℂ) t := by
  have he := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (clm_at (orbit_deriv H A t) v)
  convert he using 1
  · rfl
  change _ = ⟪u,generator H (orbit H A t) v⟫_ℂ
  have hsym (x y : E) : ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ := by
    conv_lhs => rw [← h,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [generator,action,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,smul_apply,smul_apply,hv,
    map_smul,map_smul,inner_sub_right,inner_smul_right,← hsym,hu,inner_smul_left,
    inner_smul_right,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem matrix_orbit (h : star H = H) (hu : H u = (α:ℂ) • u)
    (hv : H v = (β:ℂ) • v) (A : Obs E) (t : ℝ) :
    ⟪u,orbit H A t v⟫_ℂ = wave (α-β) t * ⟪u,A v⟫_ℂ := by
  let f := fun s => wave (α-β) (t-s)*⟪u,orbit H A s v⟫_ℂ
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have he := (wave_deriv (α-β) (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    convert he.mul (matrix_deriv h hu hv A s) using 1
    · rfl
    simp only [Function.comp_apply,neg_smul,one_smul]
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f,sub_self,sub_zero,orbit_zero,wave,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul] using he

end FCI.Flow
