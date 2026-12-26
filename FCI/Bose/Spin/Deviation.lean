module

public import FCI.Bose.Spin.Relative
public import FCI.Bose.Spin.Complex
public import FCI.SmallGlobal

/-!
# Doublet projection and the small global correction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Bridge

section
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
    (show Bose.Dark t N _ from V.starProjection_apply_mem x).sector.charge_eq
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
  have hh := (show Bose.Dark t N _ from V.starProjection_apply_mem v).sector.charge_eq
  rw [hh,(show Bose.Dark t n v from hv).sector.charge_eq,map_smul,← sub_eq_zero,← sub_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn.ne'))

theorem mean2_bound (hd : finrank ℂ V = 2) (A : EndC L H) : ‖mean2 V A‖ ≤ ‖A‖ := by
  have he (w : V) (hn : ‖w‖ = 1) : ‖⟪w.val,A w.val⟫_ℂ‖ ≤ ‖A‖ := by
    change ‖w.val‖ = 1 at hn
    refine (norm_inner_le_norm ..).trans ?_
    rw [hn,one_mul]
    exact (A.le_opNorm _).trans_eq (by rw [hn,mul_one])
  rw [mean2_sum,norm_mul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    he _ ((stdOrthonormalBasis ℂ V).norm_eq_one i)) (by positivity)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,hd,nsmul_eq_mul]
  norm_num
  linarith

theorem mean2_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (mean2 V A) = mean2 V A := by
  rw [mean2_sum,Complex.star_def,map_mul,map_inv₀,map_ofNat,map_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [inner_conj_symm,symmetric_of_star ha]

theorem centered_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (centeredPart V A) = centeredPart V A := by
  rw [centeredPart,star_sub (V.starProjection * A * V.starProjection)
    (mean2 V A • V.starProjection),star_mul,star_mul,star_smul,mean2_self ha,projection_star,ha,
    mul_assoc]

theorem centered_supported (ha : Conserves A.toLinearMap) (N : ℕ) (t : Twist) :
    Supported univ 0 (centeredPart (ground L H t N) A) := by
  have hp := global_spin (projection_charge L H N t)
  simpa only [zero_add,centeredPart] using ((hp.mul (global_spin ha)).mul hp).sub
    (hp.smul (mean2 (ground L H t N) A))
end

section
variable {L H n N : ℕ} {t : Twist} {A : EndC L H}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ}
theorem SqrtTail.tiny {d : ℤ} (hν : 0 < ν) (hl : 1 ≤ l) (hM : 0 ≤ M)
    (ha : Supported univ d A) (he : ‖A‖ ≤ M*attenuation ν (√(2*(L+(H:ℝ))))) (x : Cell L H) :
    SqrtTail x d ν l M A := by
  refine ⟨hν,hl,he.trans (mul_le_of_le_one_right hM
    (attenuation_le hν.le (sqrt_nonneg _))),fun z hz => ?_⟩
  by_cases hh : 2*(L+(H:ℝ)) ≤ z^2
  · refine ⟨A,by rw [sites_cover x hh]; exact ha,?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg hM (attenuation_pos ..).le
  · refine ⟨0,.zero _ _,?_⟩
    rw [sub_zero]
    have hu := sqrt_le_sqrt (le_of_not_ge hh)
    rw [sqrt_sq (by linarith)] at hu
    exact he.trans (mul_le_mul_of_nonneg_left (attenuation_mono hν.le (by linarith)) hM)

theorem Blind.correction (h : Blind (ground L H t N) m ε) (he : 0 ≤ ε)
    (hε : ε ≤ attenuation ν (√(2*(L+(H:ℝ))))) (hν : 0 < ν)
    (hl : 1 ≤ l) (hm : l^2 ≤ m) (ha : Supported (sites (inside x (l^2))) 0 A) (hM : ‖A‖ ≤ M) :
    SqrtTail x 0 ν l (2*M) (centeredPart (ground L H t N) A) := by
  have hp := (norm_nonneg _).trans hM
  refine SqrtTail.tiny hν hl (by positivity) (centered_supported ha.conserves N t) ?_ x
  refine (h.operator he (ha.mono (sites_mono (inside_mono hm x))).mem).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hε he (by positivity)
end

end FCI.Bose.Spin
