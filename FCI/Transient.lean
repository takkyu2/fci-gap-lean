module

public import FCI.TailProduct
public import FCI.StretchRate

/-!
# The time-dependent part of the cooling evolution
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace FCI.Cooling.Pulse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {p : Pulse E} {γ a t : ℝ}

def transient (p : Pulse E) (t : ℝ) (X : Obs E) := p.run t X - p.terminal X

namespace Gapped
variable (h : Gapped p γ a)
include h

theorem terminal_sub (A B : Obs E) : p.terminal (A-B) = p.terminal A - p.terminal B := by
  apply tendsto_nhds_unique (h.op_tends _)
  simpa only [map_sub] using (h.op_tends A).sub (h.op_tends B)

theorem transient_change (ht : 0 ≤ t) (A B : Obs E) :
    ‖p.transient t A - p.transient t B‖ ≤ 2*‖A-B‖ := by
  rw [transient,transient,sub_sub_sub_comm,← map_sub,← h.terminal_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (p.contractive _ ht _) (h.terminal_bound _))

theorem transient_kill {A : Obs E} {v : E} (hv : p.rate v = 0) (ha : A v = 0) (s : ℝ) :
    p.transient s A v = 0 := by
  rw [transient,sub_apply,run_kill hv ha,h.terminal_kill hv ha,sub_self]

theorem transient_derivative (A : Obs E) (v : E) (s : ℝ) :
    HasDerivAt (fun t => val (p.run t A) v) (val (p.gen (p.transient s A)) v) s := by
  rw [transient,map_sub,h.gen_terminal,sub_zero]
  exact p.derivative' A v s

end Gapped
end FCI.Cooling.Pulse

namespace FCI.Box
open Cooling Screen Fock
variable {L H : ℕ} [NeZero L] [NeZero H]
  {x : Cell L H} {p : Pulse (Space L H)} {X : EndC L H} {r D C m t z : ℝ}

theorem MixingData.duration (h : MixingData p r D C)
    (hm : 1 ≤ m) (hx : Supported (sites (inside x m)) 0 X)
    (ht : 0 ≤ t) (hz : t ≤ z) :
    ∃ Y : EndC L H, Supported (sites (inside x (window r D m z))) 0 Y ∧
      ‖p.transient t X - Y‖ ≤
      (2*edgeFactor r + mixCost r D C) * ‖X‖ * (m^2*timeFactor z) := by
  have he := ht.trans hz
  obtain ⟨A,ha,h₁⟩ := h.near hm hx he ht (by linarith)
  obtain ⟨B,hb,h₂⟩ := h.near hm hx he he (by linarith)
  refine ⟨_,ha.sub hb,?_⟩
  have h₃ := h.mix _ _ hm _ hx z he
  rw [norm_sub_rev] at h₃
  rw [Pulse.transient,sub_sub_sub_comm]
  have h₄ := norm_sub_le (p.run t X - A) (p.terminal X - B)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (p.terminal X) (p.run z X) B
  linarith only [h₁,h₂,h₃,h₄,h₅]

end FCI.Box
