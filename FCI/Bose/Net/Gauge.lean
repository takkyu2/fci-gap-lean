module

public import FCI.Bose.Net.Taylor
public import FCI.SlideBound
public import FCI.Bose.Pour.Beam
public import FCI.Bose.Canonical.Ceiling

/-!
# Separate the large cell phase from uniformly holomorphic rows
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}
open _root_.FCI.Frame
variable {p i : Orb (Cell L H)} {C : ℝ}

theorem subsite_norm (α : Fin 2) : ‖subsite α‖ ≤ 2 := by
  refine (lattice_upper _).trans ?_
  simp only [point,Int.natAbs_natCast,Int.natAbs_zero,Nat.cast_zero,add_zero]
  have h : (α.val:ℝ) ≤ 1 := by exact_mod_cast show α.val ≤ 1 by omega
  linarith

theorem tile_norm (i : Orb (Cell L H)) : ‖Bose.tile i‖ ≤ 4*((L:ℝ)+H)+2 := by
  refine (norm_add_le ..).trans ?_
  have h : ‖pos (loc i.1)‖ ≤ 4*((L:ℝ)+H) := by
    refine (lattice_upper _).trans ?_
    simp only [wide,AddMonoidHom.coe_mk,ZeroHom.coe_mk,loc,Int.natAbs_mul,Int.natAbs_natCast,
      show (2:ℤ).natAbs = 2 by decide,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) H,show (i.1.1.val:ℝ) ≤ L by exact_mod_cast i.1.1.isLt.le,
      show (i.1.2.val:ℝ) ≤ H by exact_mod_cast i.1.2.isLt.le]
  linarith only [h,subsite_norm i.2]

def radial (z u : ℂ) := Complex.exp ((skew z u-(‖u‖:ℂ)^2/2)/2)

theorem radial_le (z u : ℂ) : ‖radial z u‖ ≤ 1 := by
  rw [radial,Complex.norm_exp,Complex.div_ofNat_re]
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (translation_real ..) (by norm_num))

theorem radial_drift (i : Orb (Cell L H)) (hu : ‖u‖ ≤ 1) :
    ‖radial (Bose.tile i) u-1‖ ≤ (8*((L:ℝ)+H)+5)*‖u‖ := by
  unfold radial
  refine (exp_drift ?_).trans ?_
  · rw [Complex.div_ofNat_re]
    exact div_nonpos_of_nonpos_of_nonneg (translation_real ..) (by norm_num)
  rw [norm_div,Complex.norm_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_pow,Complex.norm_real,norm_norm,Complex.norm_ofNat]
  linarith only [skew_bound (Bose.tile i) u,
    mul_le_mul_of_nonneg_right (tile_norm i) (norm_nonneg u),
    mul_le_mul_of_nonneg_left hu (norm_nonneg u),norm_nonneg u]

def core (t : Twist) (i p : Orb (Cell L H)) (u : ℂ) :=
  (scalar (loc i.1) i.2)⁻¹ * Complex.exp (-conj (Bose.tile i)*u/2) * assay t p (Bose.tile i+u)

theorem core_diff (t : Twist) (i p : Orb (Cell L H)) : Differentiable ℂ (core t i p) := by
  unfold core
  exact (by fun_prop : Differentiable ℂ
    (fun u => (scalar (loc i.1) i.2)⁻¹ * Complex.exp (-conj (Bose.tile i)*u/2))).mul
    ((assay_diff t p).comp (differentiable_const _ |>.add differentiable_id))

theorem shifted_eq (t : Twist) (i p : Orb (Cell L H)) (u : ℂ) :
    shifted t u i p = radial (Bose.tile i) u * core t i p u := by
  rw [shifted,core,radial,displacer,Complex.ofReal_pow]
  have he (z : ℂ) : Complex.exp ((-conj u*z-(‖u‖:ℂ)^2/2)/2) =
      Complex.exp ((skew z u-(‖u‖:ℂ)^2/2)/2) * Complex.exp (-conj z*u/2) := by
    rw [← Complex.exp_add,skew]
    congr 1
    ring
  rw [he]
  ring


end FCI.Bose.Net
