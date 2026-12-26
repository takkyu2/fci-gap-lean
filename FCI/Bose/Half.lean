module

public import FCI.Bose.Period
public import FCI.Bose.Entire

/-!
# Four distinct half-periods on the doubled rectangular lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

theorem pos_inj : Function.Injective pos := Z_injective.comp wide_inj

theorem unit_period (i : Site) : Z (turn 2 1 i) = pos i := by
  simp [pos,wide,turn]

theorem double_turn (i : Site) : turn 2 2 i = i+i := by
  ext <;> simp [turn,two_mul]

def half (x : Box.Cell 2 2) := pos (Box.loc x)/2

theorem half_distinct : Box.Distinct 2 1 half := by
  intro x y i j h
  rw [half,half,unit_period,unit_period] at h
  apply Box.cells_distinct (i := i) (j := j)
  rw [← Z_add,← Z_add,double_turn,double_turn]
  apply congrArg Z
  apply pos_inj
  rw [pos_add,pos_add,pos_add,pos_add]
  linear_combination 2*h

theorem half_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ht : Box.Growth 1 f)
    (hh : ∀ i : Site, f (pos i/2) = 0) : f = 0 := by
  ext1 z
  by_contra hc
  let l : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  have he : l (f z) ≠ 0 := hc
  have hz : Box.AtMarks 2 1 half f l (fun _ => 1) := by
    intro x j n hn
    change n < 1 at hn
    rw [show n = 0 by omega,iteratedDeriv_zero,half,unit_period,
      show pos (Box.loc x)/2 + pos j = pos (Box.loc x+(j+j))/2 by
        rw [pos_add,pos_add]; ring,hh,map_zero]
  have hd := Box.degree_marks half_distinct (show (0:ℝ) ≤ 1 by norm_num) hf he ht
    (fun _ => Nat.one_pos) hz
  norm_num [Box.Cell] at hd

end FCI.Bose
