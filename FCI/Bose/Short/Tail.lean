module

public import FCI.Bose.Short.Symbol

/-!
# The same exponential weight controls the truncated tail at every twist
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short

open Fock Box Harmonic Matrix _root_.FCI.Frame Berry
variable {L H R N : ℕ} {θ : Twist} {r μ ε δ : ℝ}

def total (r : ℝ) := ∑ i : Fin 2, ∑ j : Fin 2, mass r (fun z => edge z i j)
def weightedTail (s : ℝ) (R : ℕ) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑' z : outside R, Harmonic.cost s (fun w => edge w i j) z.val

theorem mass_le_total (r : ℝ) (i j : Fin 2) :
    mass r (fun z => edge z i j) ≤ total r := by
  apply le_trans (single_le_sum (f := fun j => mass r (fun z => edge z i j))
    (fun _ _ => mass_nn _ _) (mem_univ j))
  apply single_le_sum _ (mem_univ i)
  exact fun _ _ => sum_nonneg fun _ _ => mass_nn _ _

theorem estimates :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ i j, Expands r (fun t => kinetic t.1 t.2 i j) (fun z => edge z i j)) ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      ∀ R x y i j, ‖kinetic x y i j - symbol R x y i j‖ ≤ exp (-r*R)*C := by
  obtain ⟨r,hr,hh⟩ := series
  have hu : total r < total r + 1 := by linarith
  have hp := (mass_nn r _).trans (mass_le_total r 0 0)
  refine ⟨r,total r+1,hr,hp.trans_lt hu,hh,?_,?_⟩
  · intro s hs R
    apply le_trans _ (mul_le_mul_of_nonneg_left hu.le (Real.exp_pos _).le)
    unfold total weightedTail
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hh i j).tail hs R
  · intro R x y i j
    rw [symbol_entry R i j (x,y)]
    exact ((hh i j).error hr.le R (x,y)).trans
      (mul_le_mul_of_nonneg_left ((mass_le_total r i j).trans hu.le) (Real.exp_pos _).le)

structure Rate where
  r : ℝ
  pos : 0 < r
  series : ∀ i j, Expands (20*r) (fun t => kinetic t.1 t.2 i j) (fun z => edge z i j)

theorem rates : Nonempty Rate := by
  obtain ⟨r,hr,he⟩ := series
  exact ⟨r/20,by positivity,by rwa [show 20*(r/20) = r by ring]⟩

namespace Rate

variable {L H : ℕ} [NeZero L] [NeZero H] (p : Rate)

def C := total (20*p.r)
def tail (R : ℕ) := exp (-(10*p.r)*R)*p.C

theorem nn : 0 ≤ p.C := (mass_nn _ _).trans (mass_le_total _ 0 0)

theorem entry_bound (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    ‖kin L H t (x,i) (y,j)‖ ≤ decay (5*p.r) x y * p.C := by
  rw [kin,fold_entry,show 5*p.r = (10*p.r)/2 by ring]
  have h := (p.series i j).lower (show 10*p.r ≤ 20*p.r by linarith only [p.pos])
  have hi := h.finite.tsum_le_tsum (cost_mono
    (show 10*p.r ≤ 20*p.r by linarith only [p.pos]) _) (p.series i j).finite
  exact entry_decay (by linarith only [p.pos] : 0 ≤ 10*p.r)
    ⟨_,h,hi.trans (mass_le_total ..)⟩ t x y

theorem tail_bound (R : ℕ) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    ‖fold L H t (fun u v => symbol R u v - kinetic u v) (x,i) (y,j)‖ ≤
      decay (5*p.r) x y * p.tail R := by
  have ht := (p.series i j).remainder (show 10*p.r ≤ 20*p.r by linarith only [p.pos]) R
  rw [show 20*p.r-10*p.r = 10*p.r by ring] at ht
  have hu : Budget (10*p.r) (p.tail R) (fun w => kinetic w.1 w.2 i j - symbol R w.1 w.2 i j) := by
    simp only [symbol_entry]
    exact ht.mono (mul_le_mul_of_nonneg_left (mass_le_total ..) (exp_pos _).le)
  rw [fold_entry,show 5*p.r = (10*p.r)/2 by ring]
  simp only [fibre,Matrix.sub_apply]
  exact entry_decay (by linarith only [p.pos] : 0 ≤ 10*p.r)
    (show Budget (10*p.r) (p.tail R) (fun w => symbol R w.1 w.2 i j - kinetic w.1 w.2 i j) from
      by simpa only [neg_sub] using hu.neg) t x y

end Rate

end FCI.Bose.Short
