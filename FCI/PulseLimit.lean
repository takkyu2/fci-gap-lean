module

public import FCI.PulseTail

/-!
# Infinite time expectations and the exact kernel comparison

The limiting functional inherits every quadratic-form inequality valid
on the kernel. This assertion applies to nonlocal test operators as well.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {γ a t : ℝ} {A B : Obs E}

def limit (p : Pulse E) (A : Obs E) (v : E) : ℝ := limUnder atTop (fun s => val (p.run s A) v)

theorem Gapped.small (h : Gapped p γ a) (M : ℝ) (v : E) :
    Tendsto (fun t => exp (-(a/2*t))*p.budget γ M v) atTop (𝓝 0) := by
  simpa only [Function.comp_def,id_eq,zero_mul] using
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (half_pos h.speed))).mul_const (p.budget γ M v)

theorem Gapped.tends (h : Gapped p γ a) (A : Obs E) (v : E) :
    Tendsto (fun s => val (p.run s A) v) atTop (𝓝 (p.limit A v)) := by
  suffices hh : CauchySeq (fun s => val (p.run s A) v) by
    obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp hh
    rwa [limit,hx.limUnder_eq]
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.small (‖A‖+‖A‖) v).eventually_lt_const hε)
  refine ⟨max T 0,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  rcases le_total m n with he|he
  · rw [abs_sub_comm]
    exact (h.tail (le_of_max_le_right hm) he A v).trans_lt (hT _ (le_of_max_le_left hm))
  · exact (h.tail (le_of_max_le_right hn) he A v).trans_lt (hT _ (le_of_max_le_left hn))

theorem Gapped.error (h : Gapped p γ a) (ht : 0 ≤ t) (A : Obs E) (v : E) :
    |p.limit A v - val (p.run t A) v| ≤
      exp (-(a/2*t))*p.budget γ (‖A‖+‖A‖) v := by
  apply le_of_tendsto ((h.tends A v).sub_const _).abs
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.tail ht hs A v

theorem Gapped.signed (h : Gapped p γ a)
    (hz : ∀ v, p.rate v = 0 → val A v ≤ 0) (v : E) : p.limit A v ≤ 0 := by
  apply le_of_tendsto_of_tendsto (h.tends A v) (h.small ‖A‖ v)
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact h.upper (val_bound A) (norm_nonneg _) hz hs v

theorem Gapped.compare (h : Gapped p γ a)
    (hz : ∀ v, p.rate v = 0 → val A v ≤ val B v) (v : E) :
    p.limit A v ≤ p.limit B v := by
  have hf := h.signed (A := A-B) (fun w hw => by rw [val_sub]; exact sub_nonpos.mpr (hz w hw)) v
  have ht := (h.tends A v).sub (h.tends B v)
  have he : p.limit (A-B) v = p.limit A v - p.limit B v := by
    apply tendsto_nhds_unique (h.tends _ _)
    simpa only [map_sub,val_sub] using ht
  exact sub_nonpos.mp (he ▸ hf)

end FCI.Cooling.Pulse
