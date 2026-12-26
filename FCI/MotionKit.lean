module

public import FCI.SeamWinding
public import FCI.FourMoment

/-!
# One common rate for the jets, complement and all velocities
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open MetricPath

structure Kit extends Control where
  valid : Rate r

theorem reduce {r s M : ℝ} {f : Twist → ℂ} (h : Budget r M f) (hs : s ≤ r) :
    Budget s M f := by
  obtain ⟨a,ha,hc⟩ := h
  exact ⟨a,ha.lower hs,((ha.lower hs).finite.tsum_le_tsum (cost_mono hs _) ha.finite).trans hc⟩

theorem kit_exists : Nonempty Kit := by
  obtain ⟨r,h⟩ := some_rate
  obtain ⟨p⟩ := control_exists
  have hs := lt_min h.pos p.pos
  have hc := le_trans (min_le_left r p.r) h.cap
  refine ⟨⟨⟨_,hs,hc,reduce p.mass (min_le_right ..)⟩,hs,hc,reduce h.inv (min_le_left ..),?_⟩⟩
  intro i j
  obtain ⟨a,ha⟩ := h.lower i j
  exact ⟨a,ha.lower (min_le_left ..)⟩

namespace Kit
variable (p : Kit)
def rate := p.r/64
theorem positive : 0 < p.rate := by unfold rate; have := p.pos; positivity
def jet := p.r/16
theorem jet_pos : 0 < p.jet := by unfold jet; have := p.pos; positivity

theorem budget {f : Fin 2 → Fin 2 → Twist → ℂ} (h : ∀ i j, Local p.r (f i j)) :
    ∃ C ≥ (0:ℝ), ∀ i j, Budget p.r C (f i j) := by
  choose c hc using fun i j => (h i j).budget
  refine ⟨∑ i, ∑ j, c i j,sum_nonneg fun i _ => sum_nonneg fun j _ => (hc i j).nn,
    fun i j => (hc i j).mono ?_⟩
  exact (single_le_sum (f := c i) (fun k _ => (hc i k).nn) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, c a b) (fun a _ => sum_nonneg
      (fun b _ => (hc a b).nn)) (mem_univ i))

theorem projections : ∃ C ≥ (0:ℝ), ∀ i j, Budget p.r C (fun k => P k.1 k.2 i j) :=
  p.budget p.valid.lower

theorem velocities : ∃ C ≥ (0:ℝ), ∀ i j, Budget p.r C (fun k => omega k v i j) :=
  p.budget (omega_local v p.pos.le p.cap p.valid.inv.locality)

end Kit

end Motion
end FCI.Box
