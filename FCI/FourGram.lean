module

public import FCI.QuarticKernel

/-!
# Mixed fourth-order Gram identity, before the row sums
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Hol
open Cert (orders dim rot Index₂ triples form4 centerMass rotation)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def relGram (d h g : ℕ) :=
  pairWeight * ip (relColumn t v d (2*h+1)) (relColumn t v d (2*g+1))

def colGram (T : ℕ) (i j : Index₂) :=
  pairWeight * ip (fourColumn t v T i) (fourColumn t v T j)

theorem relGram_diag (d h : ℕ) :
    relGram t v d h h = pairWeight * ‖relColumn t v d (2*h+1)‖^2 := by rw [relGram,ip_self]

theorem relGram_nn (d h : ℕ) : 0 ≤ relGram t v d h h := by
  rw [relGram_diag,pairWeight]
  positivity

theorem relGram_comm (d h g : ℕ) : relGram t v d h g = relGram t v d g h := by
  rw [relGram,relGram,ip_swap]

theorem colGram_ray (T : ℕ) (x y a b : ℝ) :
    ∑ i ∈ orders T, x^i.1*y^i.2 * (∑ j ∈ orders T, a^j.1*b^j.2*colGram t v T i j) =
      pairWeight * ip (rayColumn t v T x y) (rayColumn t v T a b) := by
  unfold rayColumn
  rw [ip_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum,colGram]
  exact sum_congr rfl fun j _ => by ring

variable [NeZero L] [NeZero H]

theorem relGram_ray (T : ℕ) (x y a b : ℝ) :
    pairWeight * ip (rayColumn t v T x y) (rayColumn t v T a b) =
    ∑ l ∈ triples T, form4 T l.1 l.2.1 x y * form4 T l.1 l.2.2 a b *
      (centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) := by
  rw [rayColumn_inner,Cert.triples_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [fFour_odd,fFour_odd,ip_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Cert.form4_product,relGram]
  ring

theorem fourGram {T : ℕ} {i j : Index₂} (hi : i ∈ orders T) (hj : j ∈ orders T) :
    colGram t v T i j = ∑ l ∈ triples T, rotation T l.1 l.2.1 i * rotation T l.1 l.2.2 j *
      (centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) :=
  Cert.mixed_unique (l := colGram t v T)
    (f := fun l => centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2)
    (fun x y a b => (colGram_ray t v T x y a b).trans (relGram_ray t v T x y a b)) hi hj

end FCI.Box
