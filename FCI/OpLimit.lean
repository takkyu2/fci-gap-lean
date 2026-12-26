module

public import FCI.PolarNorm
public import FCI.Terminal
public import FCI.PulseContract

/-!
# The operator-valued limit at fixed volume
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {γ a t s : ℝ} {A : Obs E}

def terminal (p : Pulse E) (A : Obs E) := limUnder atTop (fun t => p.run t A)

def totalBudget (p : Pulse E) (γ : ℝ) (A : Obs E) :=
  (‖A‖+‖A‖) + 2*(‖A‖+‖A‖)/γ * ‖p.rate‖

namespace Gapped
variable (h : Gapped p γ a)
include h

theorem total (ht : 0 ≤ t) (hs : t ≤ s) (A : Obs E) :
    BoundedBy (p.run s A - p.run t A) (exp (-(a/2*t))*p.totalBudget γ A) := by
  intro v
  rw [val_sub,mul_assoc]
  refine (h.tail ht hs A v).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [budget,totalBudget,add_mul (‖A‖+‖A‖),mul_assoc (2*_/γ)]
  have hp := h.pos
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (val_bound _ v)) (by positivity))

theorem norm_tail (ht : 0 ≤ t) (hs : t ≤ s) (A : Obs E) :
    ‖p.run s A - p.run t A‖ ≤ 2*(exp (-(a/2*t))*p.totalBudget γ A) := by
  refine (h.total ht hs A).norm_le ?_ ?_
  · have he := h.total ht hs (Complex.I • A)
    simpa only [map_smul,← smul_sub,totalBudget,norm_smul,Complex.norm_I,one_mul] using he
  · have hp := h.pos
    unfold totalBudget
    positivity

theorem op_tends (A : Obs E) : Tendsto (fun t => p.run t A) atTop (𝓝 (p.terminal A)) := by
  suffices hh : CauchySeq (fun t => p.run t A) by
    obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp hh
    rwa [terminal,hx.limUnder_eq]
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : Tendsto (fun t => 2*(exp (-(a/2*t))*p.totalBudget γ A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,zero_mul,mul_zero] using
      ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
        (half_pos h.speed))).mul_const (p.totalBudget γ A)).const_mul 2
  obtain ⟨T,hT⟩ := eventually_atTop.mp (he.eventually_lt_const hε)
  refine ⟨max T 0,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hs|hs
  · rw [norm_sub_rev]
    exact (h.norm_tail (le_of_max_le_right hm) hs A).trans_lt (hT _ (le_of_max_le_left hm))
  · exact (h.norm_tail (le_of_max_le_right hn) hs A).trans_lt (hT _ (le_of_max_le_left hn))

theorem terminal_val (A : Obs E) (v : E) : val (p.terminal A) v = p.limit A v := by
  have hc : Continuous (fun B : Obs E => val B v) := by unfold val; fun_prop
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp (h.op_tends A)) (h.tends A v)

theorem terminal_bound (A : Obs E) : ‖p.terminal A‖ ≤ ‖A‖ :=
  le_of_tendsto (h.op_tends A).norm ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    p.contractive t ht A)

end Gapped
end FCI.Cooling.Pulse
