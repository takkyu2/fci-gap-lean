module

public import FCI.Dressed

/-!
# Exchanging the spectator fermion with a leg of the pair

The factor on the contracted line has already been removed in
damped_square. The other two one-particle coefficients are physical.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} (t : Deformation)

def crossAtom (v : Space L H) (i j l : Index L H) (p : ℂ × ℂ) :=
  (dd t j l:ℂ) * atom t (down t l v) (down t j v) i j i l p

theorem crossAtom_cont (v : Space L H) (i j l : Index L H) : Continuous (crossAtom t v i j l) :=
  continuous_const.mul (atom_cont ..)

theorem singleLine_eq (v : Space L H) (i j : Index L H) :
    singleLine t v i j = -(∑ l, quadrature L H (crossAtom t v i j l)).re := by
  simp only [singleLine,leg,inner_sum,inner_smul_right,up,LinearMap.adjoint_inner_right,
    ← contracted_down,Complex.re_sum,Complex.re_ofReal_mul,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  have he := quad_mul L H (dd t j l:ℂ) (atom t (down t l v) (down t j v) i j i l)
  change _ = -(quadrature L H (fun p => (dd t j l:ℂ) * _)).re
  rw [← he,← atom_eq,Complex.re_ofReal_mul,dd]
  ring

def outLeg (i : Index L H) (x : ℂ) (w : Space L H) :=
  basisJet t x 0 i • dressed L H t x 1 w - basisJet t x 1 i • dressed L H t x 0 w

theorem outLeg_expand (i : Index L H) (x : ℂ) (w : Space L H) :
    outLeg t i x w = ∑ j, ((atten t j:ℂ) * wn t i j x) • down t j w := by
  simp only [outLeg,dressed,line_apply,smul_sum,← sum_sub_distrib,← mul_smul,← sub_smul,wn_eq]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem down_bn (x : ℂ) (i : Index L H) (v : Space L H) :
    down t i (bn t v x) = bn t (down t i v) x := by
  rw [bn,bn,map_smul,down,bx_mode]

theorem crossAtom_sum (v : Space L H) (i : Index L H) (x y : ℂ) :
    ∑ j, ∑ l, crossAtom t v i j l (x,y) =
      ⟪outLeg t i y (bn t v x),outLeg t i x (bn t v y)⟫_ℂ := by
  rw [outLeg_expand,outLeg_expand]
  simp only [inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    down_bn,map_mul,Complex.conj_ofReal,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [crossAtom,atom,dd,Complex.ofReal_mul]
  ring

def crossKernel (v : Space L H) (p : ℂ × ℂ) :=
  ∑ i, ⟪outLeg t i p.2 (bn t v p.1),outLeg t i p.1 (bn t v p.2)⟫_ℂ

theorem crossKernel_sum (v : Space L H) :
    crossKernel t v = fun p => ∑ i, ∑ j, ∑ l, crossAtom t v i j l p := by
  funext p
  simp only [crossKernel,crossAtom_sum t v _ p.1 p.2]

theorem crossKernel_cont (v : Space L H) : Continuous (crossKernel t v) := by
  rw [crossKernel_sum]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => crossAtom_cont ..

theorem singleCost_eq (v : Space L H) :
    singleCost t v = -(quadrature L H (crossKernel t v)).re := by
  have he : ∑ i, ∑ j, ∑ l, quadrature L H (crossAtom t v i j l) =
      quadrature L H (crossKernel t v) := by
    have ha (i j : Index L H) := quad_sum L H (crossAtom_cont t v i j)
    have hb (i : Index L H) := quad_sum L H
      (f := fun j p => ∑ l, crossAtom t v i j l p)
      (fun _ => continuous_finsetSum _ fun _ _ => crossAtom_cont ..)
    simp_rw [ha,hb]
    rw [crossKernel_sum]
    exact quad_sum _ _ fun _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => crossAtom_cont ..
  simp only [← he,singleCost,singleLine_eq,Complex.re_sum,sum_neg_distrib]

theorem singleCost_iter (v : Space L H) :
    singleCost t v = -((pairWeight:ℂ)^2 *
      ∫ x in tile L H 0, ∫ y in tile L H 0, crossKernel t v (x,y)).re := by
  rw [singleCost_eq,quad_iter L H (crossKernel_cont t v)]

end FCI.Box
