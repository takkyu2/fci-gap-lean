module

public import FCI.Bose.Canonical.RelativeColumns
public import FCI.Bose.Cert.Rotation

/-!
# Mixed Gram identity on the even spectator sector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)
open EvenCert (triples form4 rotation)

def relGram (d h g : ℕ) :=
  weight * ip (relColumn t v d (2*h)) (relColumn t v d (2*g))

def colGram (T : ℕ) (i j : Index₂) :=
  weight * ip (fourColumn t v T i) (fourColumn t v T j)

theorem relGram_diag (d h : ℕ) :
    relGram t v d h h = weight * ‖relColumn t v d (2*h)‖^2 := by rw [relGram,ip_self]

theorem relGram_nn (d h : ℕ) : 0 ≤ relGram t v d h h := by
  rw [relGram_diag,weight]
  positivity

theorem relGram_comm (d h g : ℕ) : relGram t v d h g = relGram t v d g h := by
  rw [relGram,relGram,ip_swap]

theorem colGram_ray (T : ℕ) (x y a b : ℝ) :
    ∑ i ∈ orders T, x^i.1*y^i.2 * (∑ j ∈ orders T, a^j.1*b^j.2*colGram t v T i j) =
      weight * ip (rayColumn t v T x y) (rayColumn t v T a b) := by
  unfold rayColumn
  rw [ip_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum,colGram]
  exact sum_congr rfl fun j _ => by ring

variable [NeZero L] [NeZero H]

theorem relGram_ray (T : ℕ) (x y a b : ℝ) :
    weight * ip (rayColumn t v T x y) (rayColumn t v T a b) =
    ∑ l ∈ triples T, form4 T l.1 l.2.1 x y * form4 T l.1 l.2.2 a b *
      (Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) := by
  rw [rayColumn_inner,EvenCert.triples_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [fFour_even,fFour_even,ip_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [EvenCert.form4_product,relGram]
  ring

theorem fourGram {T : ℕ} {i j : Index₂} (hi : i ∈ orders T) (hj : j ∈ orders T) :
    colGram t v T i j = ∑ l ∈ triples T, rotation T l.1 l.2.1 i * rotation T l.1 l.2.2 j *
      (Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) :=
  EvenCert.mixed_unique (l := colGram t v T)
    (f := fun l => Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2)
    (fun x y a b => (colGram_ray t v T x y a b).trans (relGram_ray t v T x y a b)) hi hj

end FCI.Bose.Canonical
