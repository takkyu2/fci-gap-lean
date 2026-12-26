module

public import FCI.LindbladTerm
public import FCI.Evolution

/-!
# Unitary conjugation as a contractive generator
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

theorem norm_adj (A : Obs E) : ‖star A‖ = ‖A‖ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]

theorem unit_vec (h : U ∈ unitary (Obs E)) (v : E) : ‖U v‖ = ‖v‖ := by
  have he := square_val U v
  rw [show star U * U = 1 from h.1,val_one] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

theorem unit_le (h : U ∈ unitary (Obs E)) : ‖U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [unit_vec h,one_mul]

theorem unit_star (h : U ∈ unitary (Obs E)) : star U ∈ unitary (Obs E) :=
  ⟨by rw [star_star]; exact h.2,by rw [star_star]; exact h.1⟩

theorem unit_prod (h : U ∈ unitary (Obs E)) (A : Obs E) :
    ‖U*A*star U‖ ≤ ‖A‖ := by
  refine (norm_mul_le ..).trans (le_trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_le (unit_star h))) ?_)
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_le h))

theorem evolve_unit (h : star K = -K) (t : ℝ) :
    evolve K t ∈ unitary (Obs E) := by
  let : NormedAlgebra ℚ (Obs E) := NormedAlgebra.restrictScalars ℚ ℂ (Obs E)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star (t • K) = -(t • K)
  rw [star_smul,star_trivial,h,smul_neg]

def adjointAction (K : Obs E) := sandwich K 1 - sandwich 1 K

omit [FiniteDimensional ℂ E] in
theorem action (K X : Obs E) : adjointAction K X = K*X-X*K := by
  rw [adjointAction,sub_apply,sandwich_apply,sandwich_apply,mul_one,one_mul]

omit [FiniteDimensional ℂ E] in
theorem action_norm (K : Obs E) : ‖adjointAction K‖ ≤ 2*‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [action]
  exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))

theorem action_eq (h : star K = -K) (t : ℝ) (A : Obs E) :
    evolve (adjointAction K) t A = evolve K t * A * star (evolve K t) := by
  let f := fun t => evolve K t * A * star (evolve K t)
  have hf (s : ℝ) : HasDerivAt f (adjointAction K (f s)) s := by
    have he : HasDerivAt (evolve K) (K*evolve K s) s := hasDerivAt_exp_smul_const' K s
    have hd := (he.mul_const A).mul he.star
    simpa only [Pi.mul_def,f,action,star_mul,h,mul_neg,sub_eq_add_neg,mul_assoc] using! hd
  have hd (s : ℝ) : HasDerivAt (fun u => evolve (adjointAction K) (t-u) (f u)) 0 s := by
    simpa only [sub_self,map_zero] using! duhamel (adjointAction K) t (hf s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  simpa only [f,sub_zero,sub_self,evolve_zero,one_mul,star_one,mul_one,one_apply_eq_self] using he

theorem action_contracts (h : star K = -K) : Contractive (adjointAction K) := by
  intro t _ A
  rw [action_eq h]
  exact unit_prod (evolve_unit h t) A

end FCI.Flow
