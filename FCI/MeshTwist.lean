module

public import FCI.FlatMesh

/-!
# Twist increments including the wrapping edges
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box.Mesh

variable {k L H : ℕ} [NeZero k] [NeZero L] [NeZero H]

def angle (k : ℕ) := 2*π/k
def point (t : Twist) (p : Cell k k) : Twist :=
  (t.1+angle k*p.1.val,t.2+angle k*p.2.val)

theorem point_zero (t : Twist) : point t (0 : Cell k k) = t := by
  simp [point]

theorem wrap (x : ℝ) (i : Fin k) (r : ℤ) :
    cis ((x+angle k*(i+1).val)*r) = cis (((x+angle k*i.val)+angle k)*r) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Fin.val_add_one]
    split
    next h =>
      subst i
      simp only [Fin.val_last,Nat.cast_zero,mul_zero,add_zero]
      have he : (x+angle (n+1)*n+angle (n+1))*r = x*r+2*π*r := by
        unfold angle
        push_cast
        field_simp
        ring
      rw [he,cis_add,cis_one,mul_one]
    next =>
      push_cast
      congr 1
      ring

def dx (L H k : ℕ) := twistShift L H (angle k,0)
def dy (L H k : ℕ) := twistShift L H (0,angle k)

theorem increment (t s : Twist) :
    Sends L H t (t+s) (twistShift L H s) := by
  intro z j
  rw [← skew,skew_shift,twistFactor,twistFactor]
  have he : conj (cis (s.1*j.1)*cis (s.2*j.2)) =
      Complex.exp (-(((s.1*j.1+s.2*j.2:ℝ):ℂ)*Complex.I)) := by
    rw [← cis_add,← cis_neg,cis,Complex.ofReal_neg,neg_mul]
  rw [← he]
  simp only [Prod.fst_add,Prod.snd_add,add_mul,cis_add,map_mul]
  ring

theorem east (t : Twist) (p : Cell k k) :
    Sends L H (point t p) (point t (right p)) (dx L H k) := by
  intro z j
  rw [dx,(increment (point t p) (angle k,0) z j)]
  simp only [twistFactor,point,right,Prod.fst_add,Prod.snd_add,add_zero,wrap]

theorem north (t : Twist) (p : Cell k k) :
    Sends L H (point t p) (point t (up p)) (dy L H k) := by
  intro z j
  rw [dy,(increment (point t p) (0,angle k) z j)]
  simp only [twistFactor,point,up,Prod.fst_add,Prod.snd_add,add_zero,wrap]

end FCI.Box.Mesh
