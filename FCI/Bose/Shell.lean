module

public import FCI.Bose.Trace
import Mathlib.Tactic.IntervalCases

/-!
# The six closest nonconstant Fourier terms and the absolute tail
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

def first : Finset Site := {(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

theorem away {i : Site} (hi : i ∉ first) : 3 ≤ m i := by
  by_contra! hm
  have aux (n : ℤ) (h : 3*(n.natAbs:ℤ)^2 ≤ 4*(m i:ℤ)) : -1 ≤ n ∧ n ≤ 1 := by
    have he : (m i:ℤ) ≤ 2 := by omega
    rw [Int.natAbs_sq] at h
    constructor <;> nlinarith
  obtain ⟨ha,hb⟩ := aux i.1 (coordinate i).1
  obtain ⟨hc,hd⟩ := aux i.2 (coordinate i).2
  obtain ⟨x,y⟩ := i
  dsimp only at ha hb hc hd
  interval_cases x <;> interval_cases y <;> first | exact False.elim (hi (by decide)) | norm_num [m] at hm

theorem trace_abs (x y : ℝ) (i : Site) :
    ‖traceTerm x y i‖ = (q^(m i))^2 := by
  rw [traceTerm,norm_mul,phase_norm,one_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (pow_pos q_pos _)]

theorem tail (x y : ℝ) (i : Site) (hi : i ∉ first) :
    ‖traceTerm x y i‖ ≤ q^3*off i := by
  have hz : i ≠ (0,0) := fun h => hi (h ▸ by decide)
  have hn := away hi
  have ht : 3 ≤ (m i:ℝ) := by exact_mod_cast hn
  have hq := q_pos
  rw [trace_abs,off,ite_eq_right hz,abs_coefficient,sq]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact pow_le_pow_of_le_one hq.le (by linarith [q_bounds.2]) hn
  exact le_mul_of_one_le_left (by positivity) (by linarith [neg_le_abs (1-(m i:ℝ))])

theorem trace_tail (x y : ℝ) :
    ‖(gram x y).trace - ∑ i ∈ first, traceTerm x y i‖ ≤ q^3*d := by
  let f := fun i => if i ∈ first then traceTerm x y i else 0
  have hf : HasSum f (∑ i ∈ first, traceTerm x y i) := by
    have he : ∑ i ∈ first, f i = ∑ i ∈ first, traceTerm x y i :=
      sum_congr rfl fun _ h => ite_eq_left h
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun i h => ite_eq_right h
  apply ((trace_sum x y).sub hf).norm_le_of_bounded
    ((control off off_le).1.hasSum.mul_left (q^3))
  intro i
  by_cases hi : i ∈ first
  · simp only [f,ite_eq_left hi,sub_self,norm_zero]
    have := q_pos
    unfold off
    split <;> positivity
  simpa only [f,ite_eq_right hi,sub_zero] using tail x y i hi

end FCI.Bose
