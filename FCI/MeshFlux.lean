module

public import FCI.Advance
public import FCI.MeshTwist
public import FCI.MeshTest

/-!
# Exact projective flux of the physical zero-mode transport
-/

@[expose] public section
noncomputable section
open Real Module
open scoped ComplexConjugate
namespace FCI.Box.Mesh

variable {L H N k : ℕ} [NeZero L] [NeZero H] [NeZero k]

theorem dx_eq (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    dx L H k = -(fraction L H (0,1) / k) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [dx,twistShift,angle,fraction]
  push_cast
  field_simp
  ring

theorem dy_eq (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    dy L H k = fraction L H (1,0) / k := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [dy,twistShift,angle,fraction]
  push_cast
  field_simp
  ring

theorem face_skew (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    skew (dx L H k) (dy L H k) =
      2*(π:ℂ)*Complex.I / ((L:ℂ)*H) / (k*k) := by
  rw [dx_eq,dy_eq]
  have he (u v : ℂ) : skew (-(v/k)) (u/k) = skew u v / ((k:ℂ)*k) := by
    simp only [skew,map_neg,map_div₀,map_natCast]
    ring
  rw [he,skew_both,show Frame.wedge (1,0) (0,1) = 1 by decide,Int.cast_one,one_mul]

def physical (k : ℕ) [NeZero k] (hm : L*H = 3*N) (t : Twist) :
    Flat (fun p : Cell k k => ground L H (point t p) N) where
  X := fun p => advance (east _ _) N
  Y := fun p => advance (north _ _) N
  ω := Complex.exp ((N:ℂ)*skew (dx L H k) (dy L H k))
  norm := by
    rw [skew_eq,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  flux := by
    rw [← Complex.exp_nat_mul,face_skew,cubeRoot]
    congr 1
    have he : (L:ℂ)*H = 3*N := by exact_mod_cast hm
    push_cast
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
    rw [← mul_div_assoc, mul_div_cancel₀ _ (mul_ne_zero hk hk),← mul_div_assoc,
      div_eq_div_iff (flux_ne L H) (by norm_num)]
    linear_combination -2*π*Complex.I*he
  face := fun _ => advance_weyl _ _ _ _ _

end FCI.Box.Mesh
