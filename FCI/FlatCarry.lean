module

public import FCI.SmoothDrive
public import FCI.FlatEstimate

/-!
# Exact transport of every zero under a smooth uniformly gapped deformation
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ C : ℝ} {Y J G : ℝ → Obs E} {Q : Obs E}

namespace Flat
variable (b : Window Δ) (h : Flat Δ Y J)
include h

theorem path_unit (s : ℝ) : ordered (course b Y J) s ∈ unitary (Obs E) := by
  obtain ⟨_,hg⟩ := h.driven b
  exact hg.unit _

theorem path_symmetry (hq : star Q = Q)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, Commute Q (Y t)) (s : ℝ) :
    Commute Q (ordered (course b Y J) s) := by
  obtain ⟨_,hg⟩ := h.driven b
  exact hg.commutes (fun t => transport_commutes b hq (h.floor _ (trim_mem t)).self
    (he _ (trim_mem t)) (h.diff_comm (trim_mem t) he)) s

theorem tangent (hs : s ∈ Set.Ioo (0:ℝ) 1) (v : E)
    (hv : v ∈ LinearMap.ker (Y s).toLinearMap) : Cooling.val (J s) v = 0 := by
  have ht : IsLocalMin (fun u => Cooling.val (Y u) v) s := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    exact ((h.floor s (Set.Ioo_subset_Icc_self hs)).val_zero hv).le.trans
      ((h.floor u hu).positive v)
  exact ht.hasDerivAt_eq_zero (val_deriv (h.dif s) _)

theorem zero_cost (v : E) :
    Cooling.val (Y 0) v = 0 ↔
      Cooling.val (Y 1) (ordered (course b Y J) 1 v) = 0 := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨_,hg⟩ := h.driven b
  let T := ordered (course b Y J)
  let f := fun s => Cooling.val (pull (T s) (Y s)) v
  let g := fun s => Cooling.val (pull (T s) (filtered b (Y s) (J s))) v
  have he : f 0 = Cooling.val (Y 0) v := by unfold f T; rw [hg.init,pull_one]
  rw [← he,← pull_val]
  refine zero_iff_endpoints (f := f) (g := g) (C := C*b.mass/(2*Δ))
    (continuous_iff_continuousAt.mpr fun s => (val_deriv
      (hg.pull_deriv (h.dif s)) v).continuousAt) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · unfold f
    rw [pull_val]
    exact (h.floor s hs).positive _
  · have hs' := Set.Ioo_subset_Icc_self hs
    have hd := val_deriv (hg.pull_deriv (h.dif s)) v
    rw [course_eq b hs',transport_comm b (h.floor s hs').pos (h.floor s hs').self] at hd
    exact hd
  · have hs' := Set.Ioo_subset_Icc_self hs
    unfold f g
    rw [pull_val,pull_val]
    exact (h.floor s hs').speed_bound b (h.self hs') (h.tangent hs) (hC s hs') _

end Flat
end FCI.Flow
