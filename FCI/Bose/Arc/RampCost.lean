module

public import FCI.Bose.Arc.CellSum
public import FCI.FlowCharge

/-!
# Uniform locality on convex chords and a finite-box step size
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

abbrev number (L H : ℕ) := boundedOp (Fock.charge (SiteId L H))

omit [NeZero L] [NeZero H] in
theorem self_number : star (number L H) = number L H := by
  apply bounded_self
  rw [Fock.charge,Fock.dΓ_adj,Matrix.conjTranspose_one]

theorem no_window (p : Plan L H) (a : Site) (c : Cell L H) : Inside a p false c (-1) := by
  have hn (x : Cell L H) : ¬sep c x ≤ -1 := by linarith [sep_nn c x]
  exact ⟨fun x h => (hn x h).elim,fun x h => (hn x h).elim,by simp⟩

omit [NeZero L] [NeZero H] in
theorem Plan.change_sum (p : Plan L H) (a : Site) (s t : ℝ) :
    p.ham a t - p.ham a s = ∑ x, (p.cell a t x-p.cell a s x) := by
  rw [sum_sub_distrib,Plan.assemble,Plan.assemble]

namespace Book
variable (k : Book a)

theorem starts (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Distributed (fast L H k.pos) k.cellCost (p.ham a s) :=
  ⟨p.cell a s,fun y => (k.cell h (no_window p a y) hs hs y).left,p.assemble a s⟩

theorem ramp_cost (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    Distributed (fast L H k.pos) k.cellCost (ramp (p.ham a s) (p.ham a t-p.ham a s) w) := by
  have he := ((k.starts h hs).mul ((1-w:ℝ):ℂ)).add ((k.starts h ht).mul (w:ℂ))
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1,
    show (1-w)*k.cellCost + w*k.cellCost = k.cellCost by ring,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,Complex.coe_smul,Complex.coe_smul] at he
  rw [Flow.ramp,smul_sub,← add_sub_assoc,add_sub_right_comm]
  exact he

def steps (k : Book a) (L H : ℕ) (B : ℝ) :=
  (Fintype.card (Cell L H) : ℝ) * (4*(1+B)*k.cellCost)

theorem steps_nn (L H : ℕ) (hb : 0 ≤ B) : 0 ≤ k.steps L H B := by
  have h := k.cellCost_nn
  unfold steps
  positivity

theorem chord (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖p.ham a t - p.ham a s‖ ≤ k.steps L H B * |t-s| := by
  rw [p.change_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum fun y _ => (k.cell h (no_window p a y) hs ht y).diff.norm)
  have ht' (y : Cell L H) : k.pace B s t y (-1) y = (1+B)*|t-s| := by
    simp [pace,localCost,inFactor,sep_self]
  simp only [ht',sum_const,card_univ,nsmul_eq_mul,steps]
  exact le_of_eq (by ring)

end Book

theorem Safe.number (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Commute (Arc.number L H) (p.ham a s) := by
  obtain ⟨k⟩ := books a
  exact ContinuousLinearMap.ext (k.starts h hs).full.conserves

end FCI.Bose.Canonical.Arc
