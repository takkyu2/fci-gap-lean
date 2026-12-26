module

public import FCI.ScalarShift
public import FCI.TerminalOp
public import FCI.MeshTest

/-!
# Cooling restricted to dark vectors
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {γ a : ℝ} {u v : E}

theorem gen_dark (hu : p.rate u = 0) (A : Obs E) :
    p.gen A u = - (((1/2:ℝ):ℂ) • p.rate (A u)) := by
  have hg : p.gain A u = 0 := by
    simp only [gain,sum_apply,smul_apply,pull_apply,mul_apply_eq_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases p.outcome_zero hu i with h|h <;> simp [h]
  rw [gen_apply,sub_apply,hg,smul_apply,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    hu,map_zero,add_zero,zero_sub]

theorem dark_derivative (hu : p.rate u = 0) (A : Obs E) (v : E) (s : ℝ) :
    HasDerivAt (fun r => ⟪v,p.run r A u⟫_ℂ)
      (- (((1/2:ℝ):ℂ) * ⟪v,p.rate (p.run s A u)⟫_ℂ)) s := by
  have h := ((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (clm_at (p.time' A s) u)
  change HasDerivAt _ ⟪v,p.gen (p.run s A) u⟫_ℂ s at h
  rw [gen_dark hu,inner_neg_right,inner_smul_right] at h
  exact h

theorem dark_run (hu : p.rate u = 0) (hv : p.rate v = 0) (A : Obs E) (s : ℝ) :
    ⟪v,p.run s A u⟫_ℂ = ⟪v,A u⟫_ℂ := by
  have hd (r : ℝ) : HasDerivAt (fun x => ⟪v,p.run x A u⟫_ℂ) 0 r := by
    simpa only [← rate_symm,hv,inner_zero_left,mul_zero,neg_zero] using dark_derivative hu A v r
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s 0
  simpa only [p.initial,one_apply_eq_self] using he

theorem Gapped.terminal_dark (h : Gapped p γ a) (hu : p.rate u = 0) (A : Obs E) :
    p.rate (p.terminal A u) = 0 := by
  have he := gen_dark hu (p.terminal A)
  rw [h.gen_terminal,zero_apply,eq_neg_iff_add_eq_zero,zero_add,smul_eq_zero] at he
  exact he.resolve_left (by norm_num)

theorem Gapped.dark_inner (h : Gapped p γ a) (hu : p.rate u = 0) (hv : p.rate v = 0)
    (A : Obs E) : ⟪v,p.terminal A u⟫_ℂ = ⟪v,A u⟫_ℂ := by
  have hc : Continuous (fun B : Obs E => ⟪v,B u⟫_ℂ) := by fun_prop
  refine tendsto_nhds_unique ((hc.tendsto _).comp (h.op_tends A)) ?_
  simpa only [Function.comp_def,dark_run hu hv] using
    (tendsto_const_nhds (x := ⟪v,A u⟫_ℂ) (f := (atTop : Filter ℝ)))

end FCI.Cooling.Pulse
