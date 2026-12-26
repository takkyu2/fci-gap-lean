module

public import FCI.Bose.Parent
public import FCI.Current

/-!
# Exponential moments of all four hopping numerators
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

open Harmonic Berry

def coeff (α β : Fin 2) (i : Site) := entry α β 0 0 i

theorem coeff_series (α β : Fin 2) (t : Twist) :
    HasSum (fun z => character z t * coeff α β z) (gram t.1 t.2 α β) := by
  have he : (fun z => character z t * coeff α β z) = entry α β t.1 t.2 := by
    funext z
    simp only [character,linear_apply,coeff,entry,Frame.phase,mul_zero,add_zero,
      Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  rw [he]
  exact gram_sum _ _ _ _

theorem embedding_radius (i : Site) (β : Fin 2) :
    (radius i:ℝ) ≤ ‖Z (wide i + point β)‖^2 := by
  apply le_trans _ (radius_aux _)
  norm_cast
  simp only [Harmonic.radius,wide,point,Prod.fst_add,Prod.snd_add,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,add_zero]
  omega

theorem weighted_atom {r : ℝ} (hr : r ≤ 1/16) (β : Fin 2) (i : Site) (w : ℂ) :
    weight r i * ‖atom β 0 0 i w‖ ≤ rho (wide i + point β) * exp (‖w‖^2) := by
  rw [Harmonic.weight,atom_norm,rho,← exp_add,← exp_add,exp_le_exp]
  let v := Z (wide i + point β)
  have hv : ‖v‖ ≤ ‖w‖ + ‖w-v‖ := by
    simpa only [sub_sub_cancel,norm_neg] using norm_sub_le w (w-v)
  have hu : r * radius i ≤ (1/16)*‖v‖^2 :=
    mul_le_mul hr (embedding_radius i β) (Nat.cast_nonneg _) (by norm_num)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2,sq_nonneg (‖w‖-‖w-v‖),
    sq_nonneg ‖w‖,sq_nonneg ‖w-v‖]

theorem coeff_sum {r : ℝ} (hr : r ≤ 1/16) (α β : Fin 2) :
    Summable fun i => weight r i * ‖coeff α β i‖ := by
  refine (((rho_sum.comp_injective (locate_inj β)).mul_right
    (exp (‖subsite α‖^2))).mul_left ‖weightAt α‖).of_nonneg_of_le
      (fun i => mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (fun i => ?_)
  rw [coeff,entry_eq,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weighted_atom hr β i _) (norm_nonneg _)

theorem gram_smooth : Smooth (fun t => gram t.1 t.2) := by
  intro i j
  have hh : Moments (coeff i j) :=
    moments_of_exp (by norm_num : (0:ℝ) < 1/16) (coeff_sum le_rfl _ _)
  simp_rw [← (coeff_series i j _).tsum_eq]
  exact contDiff_infty.mpr fun n => smooth_series n hh

end FCI.Bose
