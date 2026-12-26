module

public import FCI.FullCAR
public import FCI.Indistinguishable

/-!
# Ground projection on the physical charge sector
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}

theorem projection_star (V : Submodule ℂ (Space L H)) : star V.starProjection = V.starProjection := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    V.inner_starProjection_left_eq_right]

theorem projection_charge (L H N : ℕ) (t : Twist) :
    Conserves (ground L H t N).starProjection.toLinearMap := by
  let V := ground L H t N
  have hr (x) : charge _ (V.starProjection x) = (N:ℂ) • V.starProjection x :=
    (show ZeroMode t N _ from V.starProjection_apply_mem x).sector.charge_eq
  have hh : (charge (Orb (Cell L H))).IsSymmetric :=
    Level.symm (by rw [charge,dΓ_adj,Matrix.conjTranspose_one])
  intro v
  change charge _ (V.starProjection v) = V.starProjection (charge _ v)
  apply ext_inner_left ℂ
  intro u
  rw [hr,inner_smul_right,← V.inner_starProjection_left_eq_right,
    ← V.inner_starProjection_left_eq_right,← hh,hr,inner_smul_left,map_natCast]

theorem projection_miss (hn : n < N) (hv : v ∈ ground L H t n) :
    (ground L H t N).starProjection v = 0 := by
  let V := ground L H t N
  have he := (projection_charge L H N t) v
  change charge _ (V.starProjection v) = V.starProjection (charge _ v) at he
  have hh := (show ZeroMode t N _ from V.starProjection_apply_mem v).sector.charge_eq
  rw [hh,(show ZeroMode t n v from hv).sector.charge_eq,map_smul,← sub_eq_zero,← sub_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn.ne'))

theorem mean3_bound (hd : finrank ℂ V = 3) (A : EndC L H) : ‖mean3 V A‖ ≤ ‖A‖ := by
  have he (w : V) (hn : ‖w‖ = 1) : ‖⟪w.val,A w.val⟫_ℂ‖ ≤ ‖A‖ := by
    change ‖w.val‖ = 1 at hn
    refine (norm_inner_le_norm ..).trans ?_
    rw [hn,one_mul]
    exact (A.le_opNorm _).trans_eq (by rw [hn,mul_one])
  rw [mean3_sum,norm_mul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    he _ ((stdOrthonormalBasis ℂ V).norm_eq_one i)) (by positivity)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,hd,nsmul_eq_mul]
  norm_num
  linarith

theorem mean3_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (mean3 V A) = mean3 V A := by
  rw [mean3_sum,Complex.star_def,map_mul,map_inv₀,map_ofNat,map_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [inner_conj_symm,symmetric_of_star ha]

theorem centered_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (centeredPart V A) = centeredPart V A := by
  rw [centeredPart,star_sub (V.starProjection * A * V.starProjection)
    (mean3 V A • V.starProjection),star_mul,star_mul,star_smul,mean3_self ha,projection_star,ha,
    mul_assoc]

theorem centered_supported (ha : Conserves A.toLinearMap) (N : ℕ) (t : Twist) :
    Supported univ 0 (centeredPart (ground L H t N) A) := by
  have hp := (projection_charge L H N t).supported
  simpa only [zero_add,centeredPart] using ((hp.mul ha.supported).mul hp).sub
    (hp.smul (mean3 (ground L H t N) A))

end FCI.Box
