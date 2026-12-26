module

public import FCI.OnsiteRotation
public import FCI.RadiusOnsite

/-!
# A size-independent light cone for the accelerated reference motion
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Radius (Series Distributed)
open Flow Screen

namespace Params
variable {P : Params} {v} {c : Cell L H} {A : EndC L H} {C M l d : ℝ}

def amplification (P : Params) (C : ℝ) :=
  (1+P.V)*exp (Radius.speed P.V C+1)

theorem growth (P : Params) (hC : 0 ≤ C) : 1 ≤ P.amplification C :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right P.V_nn)
    (one_le_exp_iff.mpr (Radius.velocity_pos _ hC).le)

theorem shrink (P : Params) {z : ℝ} (hl : 1 ≤ l) (hz : 4*l ≤ z) (hC : 0 ≤ C)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    exp (4*P.p.rate*l^2) * P.V * exp ((Radius.speed P.V C+1)*s-(P.p.rate/2)*z^2) ≤
      P.amplification C * attenuation P.ν (z-4*l) := by
  rw [amplification,attenuation,mul_comm _ P.V,mul_assoc,mul_assoc (1+P.V),← exp_add,← exp_add]
  refine mul_le_mul (le_add_of_nonneg_left zero_le_one) (exp_le_exp.mpr ?_)
    (exp_pos _).le (by linarith [P.V_nn])
  have hb : z-4*l ≤ z^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs.2 (Radius.velocity_pos P.V hC).le,
    mul_le_mul_of_nonneg_left (show 16*l^2 ≤ z^2 by nlinarith) P.p.positive.le,
    mul_le_mul P.small hb (sub_nonneg.mpr hz) (by linarith [P.p.positive] : 0 ≤ P.p.rate/4)]

theorem Velocity.during (hv : P.Velocity v C) (hl : 1 ≤ l)
    (ha : Supported (sites (inside c (l^2))) 0 A) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    SqrtTail c 0 P.ν (4*l) (‖A‖*P.amplification C)
      (Radius.push (current L H θ v) A s) := by
  obtain ⟨_,h⟩ := current_driven (L := L) (H := H) θ v
  have he : Series (fast L H P.p.positive) c (‖A‖*exp (4*P.p.rate*l^2))
      (Radius.push (current L H θ v) A 0) := by
    rw [Radius.push,h.init,star_one,one_mul,mul_one]
    exact Radius.Series.atom (R := l^2) (sq_nonneg _) ha
  have hb : Radius.Onsite (rotations (affine v : Cell L H → ℂ)) :=
    ⟨rotation_skew _,rot_preserve _⟩
  have hk (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) s) :
      ∃ K, Distributed (fast L H P.p.positive) C K ∧
        current L H θ v t = rotations (affine v) + K :=
    ⟨_,⟨_,hv.row (angle L H θ (t*v)),strands _⟩,current_rotations ..⟩
  refine ⟨P.pos,by linarith,(unit_prod (h.unit s) A).trans
    (le_mul_of_one_le_right (norm_nonneg _) (P.growth hv.nn)),fun z hz => ?_⟩
  have hi := Radius.onsite_region (Radius.push_deriv h A) hs.1 hv.nn hb
    (fun t _ => h.skew t) hk he (z^2)
  obtain ⟨Y,hy,he⟩ := Radius.nearest (Supported.space (sites (inside c (z^2))) 0)
    (Radius.push (current L H θ v) A s)
  refine ⟨Y,hy,he.symm.le.trans (hi.trans ?_)⟩
  rw [mul_assoc ‖A‖,mul_assoc ‖A‖,mul_assoc ‖A‖]
  exact mul_le_mul_of_nonneg_left (P.shrink hl hz hv.nn hs) (norm_nonneg _)

end Params

end Motion
end FCI.Box
