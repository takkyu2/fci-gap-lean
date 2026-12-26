module

public import FCI.ClockField
public import FCI.ExpScale

/-!
# A size-independent bound on the total error of the sparse motion
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

open Filter
namespace Schedule
variable {P : Params} {K C r η J d : ℝ}

theorem decreasing (C : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℝ in atTop, C*m^k*attenuation r m ≤ (1/m^1028)/3 := by
  filter_upwards [Mesh.poly_exp (3*C) (k+1028) hr, eventually_gt_atTop (0:ℝ)] with m hm hm'
  rw [pow_add] at hm
  rw [attenuation,neg_mul,exp_neg]
  field_simp
  linarith only [hm]

omit [NeZero L] [NeZero H] in
theorem Room.volume (h : Room L H K d) : (L:ℝ)*H*Motion.extent L H ≤ (32*K)^3*d^6 := by
  have hu := h.extent
  have hl : (L:ℝ) ≤ Motion.extent L H := by unfold Motion.extent; linarith [Nat.cast_nonneg (α := ℝ) H]
  have hh : (H:ℝ) ≤ Motion.extent L H := by unfold Motion.extent; linarith [Nat.cast_nonneg (α := ℝ) L]
  have ht := Motion.extent_pos (L := L) (H := H)
  calc
    _ ≤ K*(32*d^2)*(K*(32*d^2))*(K*(32*d^2)) := by
      exact mul_le_mul (mul_le_mul (hl.trans hu) (hh.trans hu) (by positivity) (ht.le.trans hu))
        hu ht.le (mul_nonneg (ht.le.trans hu) (ht.le.trans hu))
    _ = _ := by ring

theorem far_polynomial (P : Params) (hk : 1 ≤ K) (hc : 0 ≤ C) (hb : 1 ≤ b) :
    farCost P K C (gaugeSize C b) ≤ farCost P K C (66*C) * (b:ℝ)^1024 := by
  have ht : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h : 1 ≤ (b:ℝ)^1024 := one_le_pow₀ ht
  have hf : Schedule.fee K C (gaugeSize C b) ≤ Schedule.fee K C (66*C) * (b:ℝ)^1024 := by
    unfold Schedule.fee gaugeSize
    have hg : 0 ≤ K := by linarith
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 16*K*C+2*C by positivity)]
  unfold farCost
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 6)) P.gain_nn)
    (rootVolume_nn (P.ν/8) 2)).trans_eq (by ring)

theorem budget (P : Params) (hk : 1 ≤ K) (hc : 0 ≤ C) (hr : 0 < r)
    (hj : 0 < η) (hJ : 0 ≤ J) :
    ∃ u : ℕ, ∀ {L H b : ℕ} {d : ℝ}, Room L H K d → u ≤ b → (b:ℝ) ≤ d →
      stepCost P L H K C (gaugeSize C b) d b r η J ≤ Routing.fee b := by
  let A := 6*(1+2*J)
  let W := A*P.amplification C
  let E := W*(6*C*(1+P.gain))
  let G := W*farCost P K C (66*C)
  have hw : 0 ≤ W := mul_nonneg (by unfold A; positivity) (zero_le_one.trans (P.growth hc))
  have he : 0 ≤ E := mul_nonneg hw (mul_nonneg (by positivity) (add_nonneg zero_le_one P.gain_nn))
  have hn := decreasing (E*(32*K)^3) 6 P.pos
  have hm := decreasing G 1024 (show 0 < P.ν/8 by have := P.pos; positivity)
  have hl := decreasing A 0 (show 0 < liftedRate r η/32 by have := lifted_pos hr hj; positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hn.and (hm.and hl))
  obtain ⟨u,hu⟩ := exists_nat_ge m
  refine ⟨u+1,?_⟩
  intro L H b d hd hb hbd
  have ht : m ≤ (b:ℝ) := hu.trans (Nat.cast_le.mpr (by omega))
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : E*edgeLoss L H P.ν d ≤ Routing.fee b/3 := by
    calc
      _ ≤ E*(32*K)^3*d^6*attenuation P.ν d := by
        unfold edgeLoss
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd.volume (attenuation_pos P.ν d).le) he).trans_eq ?_
        ring
      _ ≤ (1/d^1028)/3 := (hm d (ht.trans hbd)).1
      _ ≤ _ := by unfold Routing.fee; gcongr
  have h₂ : W*(farCost P K C (gaugeSize C b)*attenuation (P.ν/8) b) ≤ Routing.fee b/3 := by
    refine le_trans ?_ (hm b ht).2.1
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (far_polynomial P hk hc (by omega)) (attenuation_pos ..).le) hw).trans_eq (by unfold G; ring)
  have h₃ : A*attenuation (liftedRate r η/32) b ≤ Routing.fee b/3 := by
    simpa only [pow_zero,mul_one,Routing.fee] using (hm b ht).2.2
  unfold stepCost error
  dsimp only [E,W,A] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end Schedule

end Motion
end FCI.Box
