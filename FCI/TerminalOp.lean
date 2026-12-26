module

public import FCI.OpLimit
public import FCI.Invariant

/-!
# Action on dark vectors and stationarity of the limiting observable
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {γ a : ℝ} {A : Obs E} {v : E}

theorem gen_kill (hv : p.rate v = 0) (ha : A v = 0) : p.gen A v = 0 := by
  have hg : p.gain A v = 0 := by
    simp only [gain,sum_apply,smul_apply,pull_apply,mul_apply_eq_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases p.outcome_zero hv i with h|h <;> simp [h]
  rw [gen_apply,sub_apply,hg,smul_apply,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    ha,hv,map_zero,map_zero,add_zero,smul_zero,sub_zero]

theorem run_kill (hv : p.rate v = 0) (ha : A v = 0) (s : ℝ) : p.run s A v = 0 :=
  evolve_invariant (G := p.gen) (W := LinearMap.ker (ContinuousLinearMap.apply ℂ E v).toLinearMap)
    (ContinuousLinearMap.isClosed_ker _) (fun B hb => gen_kill hv (A := B) hb) s ha

namespace Gapped
variable (h : Gapped p γ a)
include h

theorem terminal_kill (hv : p.rate v = 0) (ha : A v = 0) : p.terminal A v = 0 := by
  have ht := (ContinuousLinearMap.apply ℂ E v).continuous.continuousAt.tendsto.comp (h.op_tends A)
  refine tendsto_nhds_unique ht ?_
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,run_kill hv ha]
    using (tendsto_const_nhds (x := (0:E)) (f := (atTop : Filter ℝ)))

theorem terminal_fixed (A : Obs E) (s : ℝ) : p.run s (p.terminal A) = p.terminal A := by
  have hg : Tendsto (fun t => s+t) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b-s)).mono fun t ht => by linarith
  refine tendsto_nhds_unique ((p.run s).continuous.continuousAt.tendsto.comp (h.op_tends A)) ?_
  simpa only [Function.comp_def,compose,mul_apply_eq_comp] using (h.op_tends A).comp hg

theorem gen_terminal (A : Obs E) : p.gen (p.terminal A) = 0 := by
  have ht := p.time' (p.terminal A) 0
  simp only [h.terminal_fixed] at ht
  exact ht.unique (hasDerivAt_const _ _)

end Gapped
end FCI.Cooling.Pulse
