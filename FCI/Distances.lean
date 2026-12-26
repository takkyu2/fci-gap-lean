module

public import FCI.RootVolume
public import FCI.DistanceCone
public import FCI.CarriedBand

/-!
# The two spatial scales and their volume bounds
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

structure Scale (L H : ℕ) (r V : ℝ) where
  dist : Cell L H → Cell L H → ℝ
  nn : ∀ x y, 0 ≤ dist x y
  symm : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  refl : ∀ x, dist x x = 0
  rate : 0 < r
  size : 0 ≤ V
  norm : ∀ x, (∑ y, exp (-(r/2)*dist x y)) ≤ V

namespace Scale

def linear (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) :
    Scale L H r (volumeSum (r/2)) :=
  ⟨sep,sep_nn,sep_symm,sep_tri,sep_self,hr,volumeSum_pos _,decay_sum (half_pos hr)⟩

theorem root_tri (x y z : Cell L H) :
    rootDist x z ≤ rootDist x y + rootDist y z := by
  apply le_of_sq_le_sq _ (add_nonneg (rootDist_nn ..) (rootDist_nn ..))
  rw [add_sq,rootDist_sq,rootDist_sq,rootDist_sq]
  linarith only [sep_tri x y z,mul_nonneg (rootDist_nn x y) (rootDist_nn y z)]

def rooted (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) :
    Scale L H r (rootVolume (r/2) 0) :=
  ⟨rootDist,rootDist_nn,rootDist_symm,root_tri,fun x => by simp [rootDist],
    hr,rootVolume_nn ..,fun x => by
      simpa only [pow_zero,one_mul,attenuation] using rootVolume_sum (half_pos hr) 0 x⟩

variable (d : Scale L H r V)
omit [NeZero L] [NeZero H]

def region (x : Cell L H) (R : ℝ) := univ.filter (fun y => d.dist x y ≤ R)
def weight (x y : Cell L H) := exp (-r*d.dist x y)
def mass (x : Cell L H) (S : Finset (Cell L H)) := ∑ y ∈ S, d.weight x y

theorem mem : y ∈ d.region x R ↔ d.dist x y ≤ R := by simp [region]

theorem monotone {R' : ℝ} (h : R ≤ R') : d.region x R ⊆ d.region x R' :=
  fun _ hy => d.mem.mpr ((d.mem.mp hy).trans h)

theorem region_ne (x : Cell L H) (h : 0 ≤ R) : (d.region x R).Nonempty :=
  ⟨x,d.mem.mpr (by rw [d.refl]; exact h)⟩

theorem positive (x y : Cell L H) : 0 < d.weight x y := exp_pos _

theorem mass_pos (c : Cell L H) (h : S.Nonempty) : 0 < d.mass c S :=
  sum_pos (fun _ _ => d.positive ..) h

theorem mass_bound (c : Cell L H) (S : Finset (Cell L H)) : d.mass c S ≤ V := by
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => (exp_pos _).le)).trans (d.norm c))
  refine sum_le_sum fun y _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (d.nn ..))
  linarith only [d.rate]

theorem mass_outside (c : Cell L H) (R : ℝ) :
    d.mass c (d.region c R)ᶜ ≤ exp (-(r/2)*R)*V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ (d.region c R)ᶜ) (fun _ _ _ => (exp_pos _).le)).trans
      (d.norm c)) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have he : R < d.dist c y := not_le.mp (fun h => (mem_compl.mp hy) (d.mem.mpr h))
  rw [weight,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he.le d.rate.le]

end Scale
end FCI.Radius
