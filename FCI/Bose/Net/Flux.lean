module

public import FCI.Bose.Net.Spread
public import FCI.Bose.Net.Advance
public import FCI.MeshFlux

/-!
# Exact projective phase on the hard-core ground spaces
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box
variable {L H N k : ℕ} [NeZero L] [NeZero H] [NeZero k]

theorem face_skew (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    skew (dx L H k) (dy L H k) / 2 =
      2*(π:ℂ)*Complex.I / ((L:ℂ)*H) / (k*k) := by
  have hu : dx L H k = 2 * Mesh.dx (2*L) H k := rfl
  have hv : dy L H k = 2 * Mesh.dy (2*L) H k := rfl
  have hs (u v : ℂ) : skew (2*u) v = 2*skew u v := by
    rw [skew,skew,map_mul,map_ofNat]
    ring
  rw [hu,hv,skew_double,hs,Mesh.face_skew]
  push_cast
  ring

def physical (k : ℕ) [NeZero k] (hm : L*H = 2*N) (t : Twist) :
    Flat (fun p : Cell k k => ground L H (Mesh.point t p) N) where
  X := fun p => advance (east _ _) N
  Y := fun p => advance (north _ _) N
  ω := Complex.exp ((N:ℂ)*(skew (dx L H k) (dy L H k)/2))
  norm := by
    rw [skew_eq,mul_div_right_comm,← mul_assoc,← Complex.ofReal_natCast,
      show (2:ℂ) = ↑(2:ℝ) by simp,← Complex.ofReal_div,← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  flux := by
    rw [← Complex.exp_nat_mul,face_skew,← Complex.exp_pi_mul_I]
    congr 1
    have he : (L:ℂ)*H = 2*N := by exact_mod_cast hm
    push_cast
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
    rw [← mul_div_assoc, mul_div_cancel₀ _ (mul_ne_zero hk hk),← mul_div_assoc,
      div_eq_iff (flux_ne L H)]
    linear_combination -π*Complex.I*he
  face := fun _ => advance_weyl _ _ _ _ _


end FCI.Bose.Net
