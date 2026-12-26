module

public import FCI.PairExpansion

/-!
# Fourier expansion with an arbitrary observable after the pair
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ}

def tested (t : Deformation) (v w : Space L H) (D : Endom L H) :=
  ∫ z in tile L H 0, (intensity none z:ℂ) * ⟪bx L H t z v,D (bx L H t z w)⟫_ℂ

def doublePair (t : Deformation) (v : Space L H) := (tested t v v (mOperator L H t)).re

theorem tested_int (t : Deformation) (v w : Space L H) (D : Endom L H) :
    IntegrableOn (fun z => (intensity none z:ℂ) * ⟪bx L H t z v,D (bx L H t z w)⟫_ℂ)
      (tile L H 0) :=
  ((Complex.continuous_ofReal.comp (intensity_cont none)).mul ((bx_diff t v).continuous.inner
    (D.continuous_of_finiteDimensional.comp (bx_diff t w).continuous))).continuousOn.integrableOn_compact
      (compact_tile ..)

theorem tested_expansion (t : Deformation) (v w : Space L H) (D : Endom L H) :
    2 * tested t v w D = ∑ i, ∑ j, (dd t i j:ℂ) *
      ⟪contracted t i j v,D (down t i (down t j w))⟫_ℂ := by
  let f := fun i j z => (dd t i j:ℂ) * ((intensity none z:ℂ) * (wr t i j z *
    ⟪bx L H t z v,D (down t i (down t j w))⟫_ℂ))
  have hi (i j : Index L H) : IntegrableOn (f i j) (tile L H 0) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp (intensity_cont none)).mul
      ((wr_cont t i j).mul ((bx_diff t v).continuous.inner continuous_const)))).continuousOn.integrableOn_compact
        (compact_tile ..)
  have he (i j : Index L H) :
      (dd t i j:ℂ) * ⟪contracted t i j v,D (down t i (down t j w))⟫_ℂ =
      ∫ z in tile L H 0, f i j z := by rw [contracted_left,← integral_const_mul]
  simp_rw [he,← integral_finsetSum _ (f := f _) (fun j _ => hi _ j)]
  rw [tested,← integral_const_mul,← integral_finsetSum _ (f := fun i z => ∑ j, f i j z)
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards with z
  have h := congrArg (fun u => (intensity none z:ℂ)*⟪bx L H t z v,D u⟫_ℂ) (bx_wedge t z w)
  simp only [map_smul,map_sum,inner_smul_right,inner_sum,mul_sum] at h
  rw [mul_left_comm,h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f; ring

theorem two_pair (t : Deformation) (v w : Space L H) :
    2 * ⟪v,mOperator L H t w⟫_ℂ = ∑ i, ∑ j, (dd t i j:ℂ) *
      ⟪contracted t i j v,down t i (down t j w)⟫_ℂ := by
  rw [pair_inner]
  exact tested_expansion t v w LinearMap.id

theorem pair_vector (t : Deformation) (v : Space L H) :
    (2:ℂ) • mOperator L H t v =
      ∑ i, ∑ j, (dd t i j:ℂ) • up t j (up t i (contracted t i j v)) := by
  apply ext_inner_right ℂ
  intro w
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal,map_ofNat,up,
    LinearMap.adjoint_inner_left,m_symm t v w,two_pair]

theorem double_pair_eq (t : Deformation) (v : Space L H) :
    doublePair t v = ∫ z in tile L H 0, intensity none z * mContact t (bx L H t z v) := by
  refine (integral_re (tested_int t v v (mOperator L H t))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [← m_energy,energy]
  exact Complex.re_ofReal_mul ..

end FCI.Box
