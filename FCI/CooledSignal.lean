module

public import FCI.SectorProjection
public import FCI.SignalSup

/-!
# An exact test in every lower charge sector that kills the triplet
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}

def sensor (p : Pulse (Space L H)) (V : Submodule ℂ (Space L H)) (A : EndC L H) :=
  p.terminal A - mean3 V A • (1:EndC L H) - centeredPart V A

theorem sensor_self (h : Pulse.Gapped p γ a) (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (sensor p V A) = sensor p V A := by
  rw [sensor,star_sub (p.terminal A - mean3 V A • (1:EndC L H)) (centeredPart V A),
    star_sub (p.terminal A) (mean3 V A • (1:EndC L H)),h.terminal_star,star_smul,star_one,
    centered_self ha,mean3_self ha,ha]

variable [NeZero L] [NeZero H]

theorem terminal_project (hr : Relaxation p t a c) (h : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (hv : v ∈ ground L H t n) :
    p.terminal A v = (ground L H t n).starProjection (A v) := by
  rw [Submodule.starProjection_apply]
  exact Mesh.terminal_readout hr h ha (⟨v,hv⟩ : ground L H t n)

theorem sensor_kills (hr : Relaxation p t a c) (h : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (N : ℕ) :
    Kills (ground L H t N) (sensor p (ground L H t N) A) := by
  intro v hv
  simp only [sensor,sub_apply,terminal_project hr h ha hv,centeredPart,mul_apply_eq_comp,
    smul_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr hv,sub_self]

theorem sensor_lower (hr : Relaxation p t a c) (h : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (hn : n < N) (hv : v ∈ ground L H t n) :
    sensor p (ground L H t N) A v =
      (ground L H t n).starProjection (A v) - mean3 (ground L H t N) A • v := by
  simp only [sensor,sub_apply,terminal_project hr h ha hv,centeredPart,mul_apply_eq_comp,
    smul_apply,one_apply_eq_self,projection_miss hn hv,map_zero,smul_zero,sub_zero]

theorem sensor_preserves (hr : Relaxation p t a c) (h : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (hn : n < N) :
    Preserves (ground L H t N) (ground L H t n) (sensor p (ground L H t N) A) := by
  refine ⟨sensor_kills hr h ha N,fun v hv => ?_⟩
  rw [sensor_lower hr h ha hn hv]
  exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (Submodule.smul_mem _ _ hv)

theorem sensor_value (hr : Relaxation p t a c) (h : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (hn : n < N) (hv : v ∈ ground L H t n) :
    Cooling.val (sensor p (ground L H t N) A) v = deviation (ground L H t N) v A := by
  rw [Cooling.val,sensor_lower hr h ha hn hv,inner_sub_right,inner_smul_right,
    ← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_eq_complex_ofReal,Complex.sub_re,mul_comm (mean3 ..),
    Complex.re_ofReal_mul,mean3_re]
  rw [deviation,sub_apply,smul_apply,smul_eq_mul]
  rfl

end FCI.Box
