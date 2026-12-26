module

public import FCI.MotionPreserve

/-!
# Affine agreement near a cell and controlled growth away from the cell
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

open Flow Cooling Screen MetricPath
open Radius (Series)

namespace Schedule
variable (f : Schedule L H) (P : Params) {c x : Cell L H} {A : EndC L H}
variable {l d b m C B M K : ℝ}

structure Central (c : Cell L H) (K d : ℝ) : Prop where
  clear : Mesh.Clear c (32*d^2)
  ratio : 1 ≤ K
  extent : Motion.extent L H ≤ K*(32*d^2)

theorem Central.offset (hc : Central c K d) (hx : sep c x ≤ 32*d^2) :
    Z (loc x) - Z (loc c) = Z (short (x-c)) := by
  have he := hc.clear.loc_add (short (x-c))
    (((component_bound _).1).trans hx) (((component_bound _).2).trans hx)
  rw [short_projects,add_sub_cancel] at he
  rw [he,Z_add,add_sub_cancel_left]

theorem Central.affine_eq (h : Central c K d) (hx : sep c x ≤ 32*d^2) :
    affine v x - affine v c = skew (Z (short (x-c))) v := by
  rw [← h.offset hx]
  simp only [affine,skew,map_sub]
  ring

theorem Central.growth (h : Central c K d) (hv : ‖v‖ ≤ C) (x : Cell L H) :
    ‖affine v x - affine v c‖ ≤ 8*K*C*sep c x := by
  have hk := h.ratio
  have hv' := (norm_nonneg _).trans hv
  have hs := sep_nn c x
  by_cases hx : sep c x ≤ 32*d^2
  · rw [h.affine_eq v hx]
    refine (skew_bound ..).trans ?_
    change 2*sep c x*‖v‖ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hv hs,
      mul_le_mul_of_nonneg_right hk (mul_nonneg hv' hs),mul_nonneg hv' hs]
  have he := (h.extent.trans (mul_le_mul_of_nonneg_left (not_le.mp hx).le (by linarith)))
  have ha (y : Cell L H) : ‖affine v y‖ ≤ 4*K*C*sep c x := by
    refine (skew_bound ..).trans ?_
    have hl : ‖Z (loc y)‖ ≤ 2*(K*sep c x) := by unfold Motion.extent at he; linarith [anchor_bound y]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      hv (norm_nonneg _) (by have : 0 ≤ K := zero_le_one.trans hk; positivity)).trans_eq (by ring)
  exact (norm_sub_le ..).trans ((add_le_add (ha x) (ha c)).trans_eq (by ring))

def errorScalar (c x : Cell L H) :=
  f.q x - f.q c - (affine v x - affine v c)

def discrepancy (c x : Cell L H) :=
  f.errorScalar v c x • countAt x +
    (strand (hop L H θ (f.vel x)) x - strand (hop L H θ v) x)

variable {v f P}
theorem Matches.equal (hm : f.Matches c v b) (hc : Central c K d) (hb : b^2 ≤ 32*d^2)
    (hx : sep c x ≤ b^2) : f.discrepancy θ v c x = 0 := by
  obtain ⟨e,h⟩ := hm x hx
  rw [discrepancy,errorScalar,hc.affine_eq v (hx.trans hb),h,sub_self,e,sub_self,
    zero_smul ℂ (countAt x),add_zero]

end Schedule

end Motion
end FCI.Box
