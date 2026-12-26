module

public import FCI.FluxFrame

/-!
# Uniform insensitivity of a local normalized trace to flat background twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

theorem phase_slope (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (t d : Twist) (hd : Axis d) :
    ∃ z, Along (fun t => tr3 (Q t * phased W x A t)) d t z ∧
      ‖z‖ ≤ 4*M^2*‖A‖*ε := by
  obtain ⟨B,X,hb,hx,hv⟩ := p.slope t d hd
  obtain ⟨G,hg,hy,hf⟩ := w.slope x t d hd
  obtain ⟨hr,hm⟩ := hf B hb
  refine ⟨_,trace_along hx (hy A),?_⟩
  obtain ⟨V,c,η,he,ht,hgap⟩ := p.band t
  rw [he] at hv ⊢
  have hA := (w.keep x t ha).enlarge (show 3*R ≤ 64*R/16 by linarith [p.radius])
  have he' := background hgap ht hv hg hA hr (p.back t) p.err
  have hp := p.positive
  have hδ := p.gap
  have hτ := duration_pos p.gap
  have hM : 0 ≤ M := zero_le_one.trans h.one
  refine he'.trans ?_
  have hu := w.norm x A t
  rw [show 4*M^2 = 2*(M+M)*M by ring]
  gcongr
  · exact h.scale
  · exact h.time

theorem phase_trace (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (ht : t ∈ Berry.cell) :
    ‖tr3 (Q t * phased W x A t) - tr3 (Q 0*A)‖ ≤ 16*π*M^2*‖A‖*ε := by
  have hp := p.positive
  have hi := cell_bound (f := fun t => tr3 (Q t * phased W x A t))
    (M := 4*M^2*‖A‖*ε) (by positivity) (fun d hd t => phase_slope p w h ha t d hd) ht
  simp only [phased,w.zero,Flow.pull_one] at hi
  exact hi.trans_eq (by ring)

end Flux
end FCI.Box
