module

public import FCI.DarkAction
public import FCI.TerminalTest

/-!
# On each charge sector the infinite-time map realizes orthogonal compression
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Fock Cooling

variable {L H n : ℕ} {t : Twist} {p : Pulse (Space L H)} {a c γ : ℝ}
    {V : Submodule ℂ (Space L H)} {A : EndC L H}

theorem readout_inner (v w : V) (A : EndC L H) :
    ⟪v.val,(readout V A w).val⟫_ℂ = ⟪v.val,A w.val⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (A w.val)

theorem readout_norm (ha : ‖A‖ ≤ 1) (v : V) : ‖(readout V A v).val‖ ≤ ‖v.val‖ := by
  let y := readout V A v
  have he := norm_inner_le_norm (𝕜 := ℂ) y.val (A v.val)
  rw [← readout_inner y v A,show readout V A v = y from rfl,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_norm,
    pow_two] at he
  rcases (norm_nonneg y.val).eq_or_lt with hz|hz
  · exact hz.symm.le.trans (norm_nonneg _)
  exact (le_of_mul_le_mul_left he hz).trans ((A.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _)))

variable [NeZero L] [NeZero H]

theorem dark (h : Relaxation p t a c) (v : ground L H t n) :
    p.rate v.val = 0 :=
  (h.1 v.val).trans (aux_kills (ZeroMode.aux_null v.property))

theorem terminal_readout (h : Relaxation p t a c) (hp : Pulse.Gapped p γ a)
    (ha : Conserves A.toLinearMap) (v : ground L H t n) :
    p.terminal A v.val = (readout (ground L H t n) A v).val := by
  let y := readout (ground L H t n) A v
  let z := p.terminal A v.val - y.val
  have hz : p.rate z = 0 := by
    rw [show z = _ - _ from rfl,map_sub,hp.terminal_dark (dark h v),dark h y,sub_zero]
  let w : ground L H t n := ⟨slice n z,ground_slice (h.zero hz) n⟩
  have hs {u : Space L H} (hu : Sector n u) : ⟪z,u⟫_ℂ = ⟪w.val,u⟫_ℂ := by
    change _ = ⟪mask (· = n) z,u⟫_ℂ
    rw [mask_symm,hu.mask_eq]
  have hv := (show ZeroMode t n v.val from v.property).sector
  have hy := (show ZeroMode t n y.val from y.property).sector
  have hv' : Sector n (A v.val) := mem_sector.mp (ha.sector n _ (mem_sector.mpr hv))
  apply sub_eq_zero.mp
  change z = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪z,p.terminal A v.val - y.val⟫_ℂ = 0
  rw [inner_sub_right,hp.dark_inner (dark h v) hz,hs hv',hs hy,readout_inner w v A,sub_self]

end FCI.Box.Mesh
