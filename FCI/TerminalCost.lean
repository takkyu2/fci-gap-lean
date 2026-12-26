module

public import FCI.DefectBound

/-!
# Infinite-time loss of charge and comparison with hole-sector bounds
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace FCI.Box
open Cooling Fock

variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist} {v : Space L H}
    {p : Pulse (Space L H)} {A : EndC L H} {a c R γ C : ℝ}

namespace Relaxation
variable (h : Relaxation p t a c)
include h

theorem form (v : Space L H) : val p.rate v = aux t v := by
  rw [val,h.1,← aux_energy,energy]

theorem gapped (hf : FarSquare L H t R γ) (hg : 0 < γ) (ha : 0 < a) :
    Pulse.Gapped p γ a := by
  have he : p.rate.toLinearMap = auxOp L H t := LinearMap.ext h.1
  refine ⟨hg,ha,fun v => ?_,fun s hs v => ?_⟩
  · have hi := hf.distance v
    rw [← he] at hi
    rw [h.form]
    exact hi
  · rw [h.form]
    exact (h.2 s hs v 0).2.1

theorem zero (hv : p.rate v = 0) : aux t v = 0 := by
  rw [← h.form,val,hv,inner_zero_right,Complex.zero_re]

omit [NeZero L] [NeZero H] in
theorem terminal (hp : Pulse.Gapped p γ a) (N : ℕ) (v : Space L H) :
    p.limit (costOp L H N) v - signed N v ∈ Set.Icc 0 (c * aux t v) := by
  exact isClosed_Icc.mem_of_tendsto ((hp.tends _ _).sub_const _)
    ((eventually_ge_atTop (0:ℝ)).mono fun s hs => (h.2 s hs v N).2.2)

theorem loss (hp : Pulse.Gapped p γ a) (hm : L*H = 3*N) (v : Space L H) :
    p.limit (costOp L H N) v ∈ Set.Icc 0 (signed N v + c * aux t v) := by
  refine ⟨?_,sub_le_iff_le_add'.mp (h.terminal hp N v).2⟩
  have he := hp.signed (A := -costOp L H N) (fun w hw => by
    rw [val_neg,costOp_val]
    exact neg_nonpos.mpr (signed_kernel hm (h.zero hw))) v
  rwa [hp.neg,neg_nonpos] at he

theorem terminal_defect (hp : Pulse.Gapped p γ a) (hm : L*H = 3*N)
    (hc : 0 ≤ C) (ha : Conserves A.toLinearMap) (hb : DefectBound t N A C) (v : Space L H) :
    |p.limit A v| ≤ C*(signed N v + c*aux t v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.loss hp hm v).2 hc)
  rw [← hp.scale]
  exact hp.abs_compare (fun w hw => by
    rw [val_smul,costOp_val]
    exact hb.kernel hm ha (h.zero hw)) v

end Relaxation
end FCI.Box
