module

public import FCI.Bose.Net.Obstruction
public import FCI.Bose.Mode
public import FCI.Reassemble

/-!
# Removal intertwines the physical slide with a one-particle matrix
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}

theorem dark_row (h : Dark t (n+1) v) (b : Orb (Cell L H) → ℂ) :
    Dark t n (Bose.row b v) := by
  refine ⟨h.low.row _,take_sector h.sector _,fun w => ?_⟩
  rw [diagonalPair,show probe L H t w (Bose.row b v) =
    Bose.row b (probe L H t w v) from row_comm ..,
    show probe L H t w (Bose.row b _) = Bose.row b (diagonalPair t v w) from
      row_comm ..,h.pair,map_zero]

theorem dark_lower (h : Dark t (n+1) v) (i : Orb (Cell L H)) :
    Dark t n (Bose.lower i v) := by
  rw [← h.low.project i]
  exact dark_row h _

variable [NeZero L] [NeZero H]

def slideOp (h : Sends L H t s u) (n : ℕ) : Module.End ℂ (Space L H) :=
  (ground L H s n).subtype.comp
    ((advance h n).comp (ground L H t n).orthogonalProjectionOnto.toLinearMap)

theorem slideOp_at (h : Sends L H t s u) (v : ground L H t n) :
    slideOp h n v.val = (advance h n v).val :=
  congrArg (fun g => (advance h n g).val)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v)

theorem slideOp_ground (h : Sends L H t s u) (n : ℕ) (v : Space L H) :
    Dark s n (slideOp h n v) :=
  (advance h n ((ground L H t n).orthogonalProjectionOnto v)).property

theorem slideOp_wave (h : Sends L H t s u) (hv : Dark t n v) :
    wave L H s n (slideOp h n v) = transport n u (wave L H t n v) := by
  exact (congrArg (wave L H s n) (slideOp_at h ⟨v,hv⟩)).trans (advance_wave h n _)

theorem slideOp_zero (h : Sends L H t s u) (hv : Dark t 0 v) :
    slideOp h 0 v = v := by
  apply sub_eq_zero.mp
  apply ((slideOp_ground h 0 v).sector.sub hv.sector).vacuum
  have he := congrFun (slideOp_wave h hv) (fun _ => 0)
  simpa [transport_apply,sub_eq_zero] using he

theorem slideOp_first (h : Sends L H t s u) (hv : Dark t (n+1) v) (z : ℂ) :
    probe L H s z (slideOp h (n+1) v) = displacer u z • slideOp h n (probe L H t (z+u) v) := by
  have hw := (slideOp_ground h (n+1) v).remove z
  have hx := (ground L H s n).smul_mem (displacer u z)
    (show slideOp h n (probe L H t (z+u) v) ∈ ground L H s n from slideOp_ground h n _)
  have he : wave L H s n (probe L H s z (slideOp h (n+1) v)) =
      wave L H s n (displacer u z • slideOp h n (probe L H t (z+u) v)) := by
    rw [map_smul,slideOp_wave h (hv.remove _)]
    funext y
    rw [← wave_cons,slideOp_wave h hv,transport_cons]
    simp only [wave_cons,Pi.smul_apply,smul_eq_mul]
  exact congrArg Subtype.val (ground_injective L H n s
    (a₁ := ⟨_,hw⟩) (a₂ := ⟨_,hx⟩) he)


def shifted (t : Twist) (u : ℂ) (i j : Orb (Cell L H)) :=
  (scalar (loc i.1) i.2)⁻¹ * displacer u (Bose.tile i) * assay t j (Bose.tile i+u)

def matrix (t : Twist) (u : ℂ) : Hopping (Cell L H) :=
  Matrix.of fun i j => shifted t u i j - shifted t 0 i j

omit [NeZero L] [NeZero H] in
theorem shifted_read (t : Twist) (u : ℂ) (i : Orb (Cell L H)) (v : Space L H) :
    Bose.row (shifted t u i) v =
      (scalar (loc i.1) i.2)⁻¹ • displacer u (Bose.tile i) • probe L H t (Bose.tile i+u) v := by
  simp only [shifted,probe,row_apply,smul_sum,mul_smul]

omit [NeZero L] [NeZero H] in
theorem shifted_zero (hv : Low (plane L H t) v) (i : Orb (Cell L H)) :
    Bose.row (shifted t 0 i) v = Bose.lower i v := by
  rw [shifted_read,add_zero,probe_sample hv,show displacer 0 (Bose.tile i) = 1 by simp [displacer],
    one_smul,inv_smul_smul₀ (scalar_ne _ _)]

theorem shifted_advance (h : Sends L H t s u) (hv : Dark t (n+1) v) (i : Orb (Cell L H)) :
    Bose.lower i (slideOp h (n+1) v) = slideOp h n (Bose.row (shifted t u i) v) := by
  have hw := (slideOp_ground h (n+1) v).low
  rw [shifted_read,map_smul,map_smul,← slideOp_first h hv,probe_sample hw,
    inv_smul_smul₀ (scalar_ne _ _)]

theorem slide_removal (h : Sends L H t s u) (hv : Dark t (n+1) v) (i : Orb (Cell L H)) :
    Bose.lower i (slideOp h (n+1) v) =
    slideOp h n (Bose.lower i v) + slideOp h n (Bose.row (matrix t u i) v) := by
  have he : Bose.row (matrix t u i) v =
      Bose.row (shifted t u i) v - Bose.row (shifted t 0 i) v := by
    simp only [matrix,Matrix.of_apply,row_apply,sub_smul,sum_sub_distrib]
  rw [shifted_advance h hv,he,shifted_zero hv.low,map_sub,add_sub_cancel]


end FCI.Bose.Net
