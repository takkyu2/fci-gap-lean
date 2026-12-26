module

public import FCI.TerminalCost

/-!
# A joint bound by the unprojected physical Hamiltonian

One choice of the chemical potential interval controls both the initial
energy of the detectors and the terminal number of missing particles.
All constants are chosen before the torus, its twist and the observable.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling Fock

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {k C c μ μ₀ : ℝ}

def CostControl (L H N : ℕ) (t : Twist) (μ c B : ℝ) :=
  ∀ v : Space L H, 2*c*aux t v + signed N v ≤ B*energy (parent L H t μ N) v

theorem CostControl.interval (h : CostControl L H N t μ₀ c C) (hc : 0 < C)
    (hμ : μ ∈ Set.Ioc 0 μ₀) :
    CostControl L H N t μ c (C*μ₀/μ) := by
  intro v
  have hp := hμ.1
  have hb := mul_nonneg (sub_nonneg.mpr hμ.2) (bare_nonneg t v)
  refine le_trans (h v) ?_
  rw [parent,parent,physical_energy,physical_energy]
  field_simp
  linarith only [hb]

theorem uniform_cost (hc : 0 < c) :
    ∃ μ₀ > 0, ∃ B > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → L*H = 3*N → ∀ t : Twist, ∀ μ ∈ Set.Ioc 0 μ₀,
        CostControl L H N t μ c (B/μ) := by
  obtain ⟨k,hk,C,hC,m₀,h⟩ := uniform_comparison 0
  let μ₀ := (1+k*(1/(2*c)))/(7*C)
  let D := 2*c*(7*C)/k
  have hp : 0 < μ₀ := by unfold μ₀; positivity
  have hd : 0 < D := by unfold D; positivity
  refine ⟨μ₀,hp,D*μ₀,mul_pos hd hp,max 7 m₀,?_⟩
  intro L H N hL hH hl hh hm t μ hμ
  refine CostControl.interval ?_ hd hμ
  intro v
  have hw := unrestricted (le_of_max_le_left hl) (le_of_max_le_left hh) hm
  have he := h.energy hC (1/(2*c))
    (le_min (le_of_max_le_right hl) (le_of_max_le_right hh)) hw t v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hd.le)
  unfold D penalized
  exact le_of_eq (by field_simp)

structure Cooled (p : Pulse (Space L H)) (t : Twist) (N : ℕ) (μ c D : ℝ) : Prop where
  relax : Relaxation p t (1/400) c
  gap : Pulse.Gapped p (1/200) (1/400)
  cost : CostControl L H N t μ c D
  filling : L*H = 3*N

namespace Cooled
variable {p : Pulse (Space L H)} {A : EndC L H} {D : ℝ}

theorem joint (h : Cooled p t N μ c D) (v : Space L H) :
    c*aux t v + p.limit (costOp L H N) v ≤ D*energy (parent L H t μ N) v := by
  refine le_trans ?_ (h.cost v)
  linarith only [(h.relax.loss h.gap h.filling v).2]

theorem detectors (h : Cooled p t N μ c D) (v : Space L H) :
    c*aux t v ≤ D*energy (parent L H t μ N) v :=
  (le_add_of_nonneg_right (h.relax.loss h.gap h.filling v).1).trans (h.joint v)

theorem transfer (h : Cooled p t N μ c D) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (ha : Conserves A.toLinearMap) (hb : DefectBound t N A C) (v : Space L H) :
    |p.limit A v| ≤ C*(D*energy (parent L H t μ N) v) := by
  refine (h.relax.terminal_defect h.gap h.filling hC ha hb v).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (h.cost v)) hC)
  linarith only [mul_nonneg hc (aux_nn t v)]

end Cooled

theorem uniform_cooling_transfer :
    ∃ R ≥ (1:ℝ), ∃ B ≥ R, ∃ K ≥ (0:ℝ), ∃ μ₀ > 0, ∃ D > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
    ∀ t : Twist, ∃ b : Bath L H t R K B (1/400), ∀ μ ∈ Set.Ioc 0 μ₀,
      Cooled b.channel t N μ (400*(K+2)) (D/μ) := by
  obtain ⟨R,hR,B,hB,K,hK,m₁,h₁⟩ := cooling
  obtain ⟨μ₀,hμ,D,hD,m₂,h₂⟩ := uniform_cost (show 0 < 400*(K+2) by positivity)
  refine ⟨R,hR,B,hB,K,hK,μ₀,hμ,D,hD,max m₁ m₂,?_⟩
  intro L H N hL hH hl hh hm t
  obtain ⟨b,hf,hb⟩ := h₁ L H (le_of_max_le_left hl) (le_of_max_le_left hh) t
  exact ⟨b,fun μ hu => ⟨hb,hb.gapped hf (by norm_num) (by norm_num),
    h₂ L H N (le_of_max_le_right hl) (le_of_max_le_right hh) hm t μ hu,hm⟩⟩

end FCI.Box
