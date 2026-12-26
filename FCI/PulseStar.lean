module

public import FCI.Transient

/-!
# Adjoint symmetry along the cooling evolution
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open scoped InnerProductSpace
namespace FCI.Cooling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem symmetric_of_star {A : Obs E} (ha : star A = A) (v w : E) :
    ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ := by
  conv_lhs => rw [← ha,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

namespace Pulse

variable (p : Pulse E) {γ a : ℝ} {A : Obs E}

theorem gen_star (X : Obs E) : star (p.gen X) = p.gen (star X) := by
  rw [p.expand]
  simp only [sum_apply,smul_apply,dissipator_apply,star_sum,star_smul,star_sub,star_add,
    star_mul,star_star,Complex.star_def,Complex.conj_ofReal,mul_assoc]
  simp only [add_comm]

theorem run_star (X : Obs E) (t : ℝ) : star (p.run t X) = p.run t (star X) := by
  let f (s : ℝ) := star (p.run s X)
  have h (s : ℝ) : HasDerivAt f (p.gen (f s)) s := by
    simpa only [gen_star] using (p.time' X s).star
  have hd (s : ℝ) : HasDerivAt (fun z => p.run (t-z) (f z)) 0 s := by
    simpa only [sub_self,map_zero] using! duhamel p.gen t (h s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [sub_self,sub_zero,initial,one_apply_eq_self,f] using he

theorem form_comm (ha : star A = A) (v : E) :
    val (p.gen A) v = ∑ i, p.a i *
      (⟪p.op i v,(A*p.op i-p.op i*A) v⟫_ℂ).re := by
  rw [gen_val _ _ (symmetric_of_star ha),gain_val,rate_inner,Complex.re_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,Complex.sub_re,
    Complex.re_ofReal_mul,mul_sub]

theorem abs_form_comm (ha : star A = A) (v : E) :
    |val (p.gen A) v| ≤ ∑ i, p.a i *
      (‖(A*p.op i-p.op i*A) v‖ * ‖p.op i v‖) := by
  rw [p.form_comm ha]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (p.pos _),mul_comm _ ‖p.op i v‖]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    (p.pos _)

variable {p}
theorem Gapped.terminal_star (h : Gapped p γ a) (X : Obs E) :
    star (p.terminal X) = p.terminal (star X) := by
  apply tendsto_nhds_unique _ (h.op_tends _)
  simpa only [run_star] using (h.op_tends X).star

theorem Gapped.transient_star (h : Gapped p γ a) (ha : star A = A) (t : ℝ) :
    star (p.transient t A) = p.transient t A := by
  rw [transient,star_sub,run_star,h.terminal_star,ha]

end Pulse
end FCI.Cooling
