module

public import FCI.CoPair

/-!
# Contraction of the contact against two canonical Fourier coefficients
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ}
variable (t : Deformation) (i j : Index L H)

def down := mode (packet t i)
def up := LinearMap.adjoint (down t i)

theorem down_anti (v : Space L H) :
    down t i (down t j v) = -down t j (down t i v) := mode_mode ..

theorem up_down [NeZero L] [NeZero H] (v : Space L H) :
    down t i (up t j v) + up t j (down t i v) = if i = j then v else 0 := by
  rw [up,down,down,car,packet_orth]
  split <;> simp

def wr (z : ℂ) := basisRow t i z * deriv (basisRow t j) z -
  deriv (basisRow t i) z * basisRow t j z

theorem wr_cont : Continuous (wr t i j) := by
  exact ((basis_diff t i).continuous.mul (basis_diff t j).deriv.continuous).sub
    ((basis_diff t i).deriv.continuous.mul (basis_diff t j).continuous)

theorem wr_flip (z : ℂ) : wr t j i z = -wr t i j z := by rw [wr,wr]; ring

def contracted (v : Space L H) : Space L H :=
  ∫ z in tile L H 0, ((intensity none z:ℂ)*conj (wr t i j z)) • bx L H t z v

theorem contracted_int (v : Space L H) :
    IntegrableOn (fun z => ((intensity none z:ℂ)*conj (wr t i j z)) • bx L H t z v)
      (tile L H 0) :=
  (((Complex.continuous_ofReal.comp (intensity_cont none)).mul
    (continuous_star.comp (wr_cont t i j))).smul
      (bx_diff t v).continuous).continuousOn.integrableOn_compact (compact_tile ..)

theorem contracted_flip (v : Space L H) : contracted t j i v = -contracted t i j v := by
  rw [contracted,contracted,← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [wr_flip,map_neg,mul_neg,neg_smul])

theorem contracted_down (k : Index L H) (v : Space L H) :
    contracted t i j (down t k v) = down t k (contracted t i j v) := by
  have he := (LinearMap.toContinuousLinearMap (down t k)).integral_comp_comm
    (contracted_int t i j v)
  exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only [LinearMap.coe_toContinuousLinearMap',map_smul,down,bx_mode])) he

theorem contracted_right (v w : Space L H) :
    ⟪w,contracted t i j v⟫_ℂ = ∫ z in tile L H 0,
      (intensity none z:ℂ) * (conj (wr t i j z) * ⟪w,bx L H t z v⟫_ℂ) := by
  rw [contracted,← integral_inner (contracted_int t i j v)]
  simp only [inner_smul_right,mul_assoc]

theorem contracted_left (v w : Space L H) :
    ⟪contracted t i j v,w⟫_ℂ = ∫ z in tile L H 0,
      (intensity none z:ℂ) * (wr t i j z * ⟪bx L H t z v,w⟫_ℂ) := by
  rw [← inner_conj_symm,contracted_right,← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,inner_conj_symm]

end FCI.Box
