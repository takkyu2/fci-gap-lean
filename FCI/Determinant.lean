module

public import FCI.Quadrature

/-!
# The unrestricted two-contraction form as a determinant
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} (t : Deformation)

def jetDet (L H : ℕ) (t : Deformation) (x y : ℂ) :=
  overlapJet L H t x y 0 0 * overlapJet L H t x y 1 1 -
    overlapJet L H t x y 0 1 * overlapJet L H t x y 1 0

theorem det_ordered (L H : ℕ) (x y : ℂ) :
    ∑ i : Index L H, ∑ j, basisJet t x 0 i * basisJet t x 1 j * conj (wn t i j y) =
      jetDet L H t x y := by
  simp only [jetDet,overlapJet,sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [wn_eq,map_sub,map_mul,map_mul]
  ring

theorem det_sum (L H : ℕ) (x y : ℂ) :
    ∑ i : Index L H, ∑ j, wn t i j x * conj (wn t i j y) = 2 * jetDet L H t x y := by
  have hd : ∑ i : Index L H, ∑ j, basisJet t x 1 i * basisJet t x 0 j * conj (wn t i j y) =
      -jetDet L H t x y := by
    rw [sum_comm,← det_ordered,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [wn,wr_flip t i j,mul_neg,map_neg,wn]
    ring
  simp only [wn_eq t _ _ x,sub_mul,sum_sub_distrib,det_ordered,hd]
  ring

def kernelDet (t : Deformation) (v : Space L H) (p : ℂ × ℂ) :=
  jetDet L H t p.1 p.2 * ⟪bn t v p.1,bn t v p.2⟫_ℂ

theorem kernel_enum (v : Space L H) (p : ℂ × ℂ) :
    ∑ i, ∑ j, atom t v v i j i j p = 2 * kernelDet t v p := by
  simp only [atom,← sum_mul,det_sum,kernelDet]
  ring

theorem kernel_cont (v : Space L H) : Continuous (kernelDet t v) := by
  have he : kernelDet t v = fun p => (2:ℂ)⁻¹ * ∑ i, ∑ j, atom t v v i j i j p := by
    funext p
    rw [kernel_enum,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [he]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => atom_cont ..)

theorem pairCost_eq (v : Space L H) :
    pairCost t v = (quadrature L H (kernelDet t v)).re := by
  have he : ∑ i, ∑ j, ⟪contracted t i j v,contracted t i j v⟫_ℂ =
      2 * quadrature L H (kernelDet t v) := by
    simp_rw [atom_eq,quad_sum L H (f := fun j => atom t v v _ j _ j)
      (fun _ => atom_cont ..)]
    rw [quad_sum L H (f := fun i p => ∑ j, atom t v v i j i j p)
      (fun _ => continuous_finsetSum _ fun _ _ => atom_cont ..),quad_mul]
    simp only [kernel_enum]
  have hh := congrArg Complex.re he
  have h (w : Space L H) : (⟪w,w⟫_ℂ).re = ‖w‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  simp only [Complex.re_sum,h,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at hh
  rw [pairCost,hh]
  ring

theorem pairCost_iter (v : Space L H) :
    pairCost t v = ((pairWeight:ℂ)^2 *
      ∫ x in tile L H 0, ∫ y in tile L H 0, kernelDet t v (x,y)).re := by
  rw [pairCost_eq,quad_iter L H (kernel_cont t v)]

end FCI.Box
