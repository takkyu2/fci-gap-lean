module

public import FCI.Reassemble

/-!
# Linear extension of the shift and removal of a single particle
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Jets
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}

theorem ZeroMode.mode (h : ZeroMode t (n+1) v) (b : Orb (Cell L H) → ℂ) :
    ZeroMode t n (mode b v) := by
  refine ⟨h.sector.mode _,h.low.mode _,fun z => ?_⟩
  change modes L H t z 0 (modes L H t z 1 (Fock.mode b v)) = 0
  have he : modes L H t z 0 (modes L H t z 1 v) = 0 := h.pair z
  have hm (i) (w) : modes L H t z i (Fock.mode b w) =
      -Fock.mode b (modes L H t z i w) := mode_mode _ _ _
  rw [hm,map_neg,hm,he,map_zero,neg_zero,neg_zero]

theorem ZeroMode.ann (h : ZeroMode t (n+1) v) (i : Orb (Cell L H)) :
    ZeroMode t n (ann i v) := by
  rw [← h.low.project i]
  exact h.mode _

variable [NeZero L] [NeZero H]

def slideOp (h : Sends L H t s u) (n : ℕ) : Module.End ℂ (Space L H) :=
  (ground L H s n).subtype.comp
    ((advance h n).comp (ground L H t n).orthogonalProjectionOnto.toLinearMap)

theorem slideOp_at (h : Sends L H t s u) (v : ground L H t n) :
    slideOp h n v.val = (advance h n v).val :=
  congrArg (fun g => (advance h n g).val)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v)

theorem slideOp_ground (h : Sends L H t s u) (n : ℕ) (v : Space L H) :
    ZeroMode s n (slideOp h n v) :=
  (advance h n ((ground L H t n).orthogonalProjectionOnto v)).property

theorem slideOp_wave (h : Sends L H t s u) (hv : ZeroMode t n v) :
    wave L H s n (slideOp h n v) = move n u (wave L H t n v) := by
  exact (congrArg (wave L H s n) (slideOp_at h ⟨v,hv⟩)).trans (advance_wave h n _)

theorem slideOp_zero (h : Sends L H t s u) (hv : ZeroMode t 0 v) :
    slideOp h 0 v = v := by
  apply sub_eq_zero.mp
  apply ((slideOp_ground h 0 v).sector.sub hv.sector).vacuum
  have he := congrFun (slideOp_wave h hv) (fun _ => 0)
  simpa [move_apply,sub_eq_zero] using he

theorem slideOp_first (h : Sends L H t s u) (hv : ZeroMode t (n+1) v) (z : ℂ) :
    oneRow s (slideOp h (n+1) v) z = shiftAmp u z • slideOp h n (oneRow t v (z+u)) := by
  have hw := (slideOp_ground h (n+1) v).remove z
  have hx := (ground L H s n).smul_mem (shiftAmp u z)
    (show slideOp h n (oneRow t v (z+u)) ∈ ground L H s n from slideOp_ground h n _)
  have he : wave L H s n (oneRow s (slideOp h (n+1) v) z) =
      wave L H s n (shiftAmp u z • slideOp h n (oneRow t v (z+u))) := by
    rw [map_smul,slideOp_wave h (hv.remove _)]
    funext y
    rw [← wave_cons,slideOp_wave h hv,move_cons]
    simp only [wave_cons,Pi.smul_apply,smul_eq_mul]
  exact congrArg Subtype.val (ground_injective L H n s
    (a₁ := ⟨_,hw⟩) (a₂ := ⟨_,hx⟩) he)

end FCI.Box
