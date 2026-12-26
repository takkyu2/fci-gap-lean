module

public import FCI.Bose.Arc.LinePrice

/-!
# Cellwise estimates for the full hopping and quartic density terms
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x : Cell L H} {a : Site}
variable {p : Plan L H} {m : Bool} {B s t l : ℝ}

structure Book (a : Site) where
  C : ℝ
  bound : Common a (extent a) C

theorem books (a : Site) : Nonempty (Book a) := by
  obtain ⟨C,hc⟩ := common a (extent a)
  exact ⟨C,hc⟩

def Plan.link (p : Plan L H) (a : Site) (s : ℝ) (j : SiteId L H) :=
  boundedOp (Bose.raise j) * boundedOp (Bose.row (p.high a s j))

namespace Book
variable (k : Book a)

def r := k.C⁻¹/2/5
theorem pos : 0 < k.r := by unfold r; have := k.bound.pos; positivity
theorem five : 5*k.r = k.C⁻¹/2 := by unfold r; ring
def cap := rowCap k.r k.C
theorem nn : 0 ≤ k.cap := cap_nn _ k.bound.pos.le

def pace (B s t : ℝ) (c : Cell L H) (l : ℝ) (x : Cell L H) := localCost (5*k.r) B s t c l x
theorem pace_nn (hb : 0 ≤ B) (s t : ℝ) (c : Cell L H) (l : ℝ) (x : Cell L H) :
    0 ≤ k.pace B s t c l x := by unfold pace localCost inFactor; positivity

theorem link (h : Safe a p B) (g : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : SiteId L H) :
    Changes (fast L H k.pos) j.2.1 0 k.cap (k.pace B s t c l j.2.1)
      (p.link a s j) (p.link a t j) := by
  have he := row_change (x:=j.2.1) (f:=p.high a s j) (g:=p.high a t j)
    k.pos k.bound.pos.le (k.pace_nn h.nn s t c l j.2.1) fun i => by
      rw [pace,k.five]
      exact k.bound.high (extent_pos _).le h g hs ht j i
  simpa only [one_mul,zero_add,neg_add_cancel] using!
    (Changes.of_fixed (raising k.pos j)).mul he

theorem beam (h : Safe a p B) (g : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : Index L H) (z : ℂ) (hz : z ∈ disk a) :
    Changes (fast L H k.pos) i.1 1 k.cap (k.pace B s t c l i.1)
      (boundedOp (Bose.row (p.signal a s i z))) (boundedOp (Bose.row (p.signal a t i z))) := by
  refine row_change k.pos k.bound.pos.le (k.pace_nn h.nn s t c l i.1) ?_
  intro j
  rw [pace,k.five]
  exact (k.bound.probes h g hs ht z (disk_bound hz) i j).smul (envelope_le z)

theorem flash (h : Safe a p B) (g : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : Index L H) (z : ℂ) (hz : z ∈ disk a) :
    Changes (fast L H k.pos) i.1 2 (k.cap*k.cap) (2*k.pace B s t c l i.1)
      (p.flash a s i z) (p.flash a t i z) := by
  have he := k.beam h g hs ht i z hz
  rw [two_mul]
  exact (he.mul he).smul coeff (by rw [Complex.norm_real,Real.norm_eq_abs]; exact coeff_abs)

def cost := volume.real (disk a) * ((k.cap*k.cap)*(k.cap*k.cap))
theorem cost_nn : 0 ≤ k.cost := by
  have ht := k.nn
  unfold Book.cost
  positivity

theorem test (h : Safe a p B) (g : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Index L H) :
    Chargeless (fast L H k.pos) i.1 k.cost (4*k.pace B s t c l i.1*k.cost)
      (p.test a s i) (p.test a t i) := by
  let F (s : ℝ) (z : ℂ) := star (p.flash a s i z) * p.flash a s i z
  have hf (s) : Continuous (F s) := (p.flash_cont a s i).star.mul (p.flash_cont a s i)
  have hg := Changes.integrate (a:=a) (hf s) (hf t) fun z hz =>
    (k.flash h g hs ht i z hz).adj.mul (k.flash h g hs ht i z hz)
  unfold cost
  convert hg using 1
  · ring
  · rfl
  · rfl
end Book

end FCI.Bose.Canonical.Arc
