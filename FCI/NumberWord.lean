module

public import FCI.Reservoir
public import FCI.ChargeAccount

/-!
# Removal of an exact number of particles, without sector restriction
-/

@[expose] public section
noncomputable section
open Module Finset
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_ann (i : ι) (v : State ι) :
    ann i (charge ι v) = charge ι (ann i v) + ann i v := by
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply,charge_at,ann_at,ann_at,charge_at]
  by_cases hi : i ∈ s
  · simp [hi]
  · rw [ite_eq_right hi,ite_eq_right hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem lower_mode (f : ι → ℂ) (v : State ι) :
    mode f (charge ι v) = charge ι (mode f v) + mode f v := by
  simp only [mode_apply,lower_ann,smul_add,sum_add_distrib,map_sum,map_smul]

theorem lower_word (fs : List (ι → ℂ)) (v : State ι) :
    word fs (charge ι v) = charge ι (word fs v) + (fs.length:ℂ) • word fs v := by
  induction fs with
  | nil => simp [word]
  | cons f fs ih =>
    simp only [word,LinearMap.comp_apply,ih,map_add,lower_mode,map_smul,
      List.length_cons,Nat.cast_succ,add_smul,one_smul]
    abel

theorem upper_word (fs : List (ι → ℂ)) (v : State ι) :
    charge ι (LinearMap.adjoint (word fs) v) =
      LinearMap.adjoint (word fs) (charge ι v) +
      (fs.length:ℂ) • LinearMap.adjoint (word fs) v := by
  have h : (word fs).comp (charge ι) =
      (charge ι).comp (word fs) + (fs.length:ℂ) • word fs :=
    LinearMap.ext (lower_word fs)
  have he := congrArg LinearMap.adjoint h
  have hc : LinearMap.adjoint (charge ι) = charge ι := by rw [charge,dΓ_adj,Matrix.conjTranspose_one]
  rw [LinearMap.adjoint_comp,map_add,LinearMap.adjoint_comp,hc,map_smulₛₗ] at he
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    starRingEnd_apply,star_natCast] using LinearMap.congr_fun he v

theorem miss_charge (fs : List (ι → ℂ)) (c : ℝ) (v : State ι) :
    charge ι (miss (word fs) c v) = miss (word fs) c (charge ι v) := by
  rw [miss_at,miss_at,map_sub,map_smul,upper_word,lower_word,map_add,map_smul]

def countIn (B : Finset ι) (v : State ι) : ℝ := ∑ i ∈ B, ‖ann i v‖^2

theorem count_energy (v : State ι) : countIn univ v = energy (charge ι) v := by
  rw [energy,charge,dΓ_expect,Complex.re_sum,countIn]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i,Matrix.one_apply_eq,one_mul]
  · exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),zero_mul]
  · simp

theorem nat_re (N : ℕ) (v : State ι) :
    ((N:ℂ) * ⟪v,v⟫_ℂ).re = N * ‖v‖^2 := by
  have hh : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,hh]

theorem signed_eq (N : ℕ) (v : State ι) :
    deficit N v - surplus N v = N * ‖v‖^2 - countIn univ v := by
  have h := charge_cost N v
  rw [inner_sub_right,Complex.sub_re,inner_smul_right,nat_re] at h
  rw [count_energy,energy]
  linarith

variable {L : Op ι} {c τ : ℝ}

def CompleteTest (L : Op ι) (c τ : ℝ) : Prop :=
  ∀ v, ‖miss L c v‖^2 + τ*‖L v‖^2 = ‖v‖^2

theorem CompleteTest.inner (h : CompleteTest L c τ) (v w : State ι) :
    (⟪miss L c v,miss L c w⟫_ℂ).re + τ * (⟪L v,L w⟫_ℂ).re = (⟪v,w⟫_ℂ).re := by
  have he := h (v+w)
  rw [map_add,map_add,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)] at he
  change _ + τ * (RCLike.re (⟪L v,L w⟫_ℂ)) = RCLike.re (⟪v,w⟫_ℂ)
  linear_combination (he - h v - h w)/2

theorem CompleteTest.charge_loss {fs : List (ι → ℂ)} (h : CompleteTest (word fs) c τ) (v : State ι) :
    countIn univ (miss (word fs) c v) + τ * countIn univ (word fs v) =
      countIn univ v - τ * fs.length * ‖word fs v‖^2 := by
  have he := h.inner v (charge ι v)
  rw [← miss_charge,lower_word,inner_add_right,Complex.add_re,inner_smul_right,
    nat_re] at he
  simp only [count_energy,energy]
  linarith only [he]

end FCI.Fock
