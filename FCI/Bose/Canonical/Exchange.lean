module

public import FCI.Bose.Canonical.RelativeThree
public import FCI.ThreeExchange
public import FCI.AbsoluteMoment

/-!
# The bosonic single contraction as an antipodal pairing
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

theorem bare_tri (x y : ℂ) :
    row L H K t y (removed t v x) = pairFactor (small x) (small y) •
      cx L H K t (small y) (bx L H K t (small x) v) := by
  rw [row_eq,removed_eq,LinearMap.smul_apply,map_smul,pairFactor,mul_smul]

theorem translated (x u : ℂ) :
    singlePlane t v x (x+large u) = 2 * (bell 2 u:ℂ) *
      ⟪tri t v 0 u (small x),tri t v u 0 (small x)⟫_ℂ := by
  rw [singlePlane,bare_tri,bare_tri,small_add,small_large,tri,tri,add_zero]
  simp only [inner_smul_left,inner_smul_right]
  have he := triScalar (small x) u
  unfold triFactor at he
  linear_combination 2 *
    ⟪cx L H K t (small x+u) (bx L H K t (small x) v),
      cx L H K t (small x) (bx L H K t (small x+u) v)⟫_ℂ * he

def antipode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : ℂ → E) (u : ℂ) :=
  2 * (bell (4/3) u:ℂ) * ⟪F (-u),F u⟫_ℂ

variable [NeZero L] [NeZero H]

theorem exchange_relative (u : ℂ) :
    averagedSingle t v u = antipode (fThree t v) u := by
  have he : averagedSingle t v u = 2 * (bell 2 u:ℂ) *
      ⟪triVec t v 0 u,triVec t v u 0⟫_ℂ := by
    simp only [averagedSingle,translated,integral_const_mul,triVec,
      pack_inner L H (tri_cont ..) (tri_cont ..)]
  rw [he,triVec_inner,map_zero,mul_zero,zero_add,add_zero,zero_sub,sub_zero,antipode,
    ← mul_assoc, mul_assoc 2]
  congr 2
  rw [bell,bell,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.normSq_eq_norm_sq]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj]
  push_cast
  ring

end FCI.Bose.Canonical
