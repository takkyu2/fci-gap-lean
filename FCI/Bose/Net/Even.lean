module

public import FCI.Bose.Net.Winding

/-!
# The even shifts act as scalars on the physical spin doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock _root_.FCI.Frame

variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist}

theorem lattice_lift (t : Twist) (a : Site) :
    ∃ T : Op (Orb (Cell L H)), Implements T (shiftCell (cellOf L H a)) (latticePhase t a) ∧
    ∃ z : ℂ, ∀ (n : ℕ) (v : Space L H), Dark t n v →
      T v = z • slideOp (cell_sends L H t a) n v := by
  obtain ⟨T,ht⟩ := monomial (shiftCell (cellOf L H a)) (latticePhase_norm t a)
  obtain ⟨z,hz⟩ := ht.vacuum_phase
  refine ⟨T,ht,z,?_⟩
  intro n v hv
  induction n generalizing v with
  | zero => rw [slideOp_zero _ hv,hz v hv.sector]
  | succ n ih =>
    have hs := mem_sector.mp (ht.conserves.sector _ _ (mem_sector.mpr hv.sector))
    apply sub_eq_zero.mp
    apply (hs.sub ((slideOp_ground _ _ _).sector.smul _)).separate
    intro i
    apply norm_eq_zero.mp
    rw [← same_norm,map_sub,map_smul,ht.step,lattice_removal hv,ih _ (dark_lower hv _),smul_comm,sub_self,norm_zero]

theorem scalar_shift (hm : L*H = 2*N) (t : Twist) (a : Site) :
    ∃ T : Op (Orb (Cell L H)), ∃ u : Orb (Cell L H) → ℂ,
      Implements T (shiftCell (cellOf L H (2 • a))) u ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ ground L H t N, T v = z • v := by
  obtain ⟨T,ht,z,hz⟩ := lattice_lift (L := L) (H := H) t (2 • a)
  obtain ⟨w,hw⟩ := cell_scalar hm t a
  have h (v) (hv : v ∈ ground L H t N) : T v = (z*w) • v := by
    rw [hz N v hv,mul_smul]
    exact congrArg (z • ·) ((slideOp_at _ ⟨v,hv⟩).trans (congrArg Subtype.val (hw ⟨v,hv⟩)))
  refine ⟨T,_,ht,z*w,?_,h⟩
  have : Nontrivial (ground L H t N) := finrank_pos_iff.mp (by rw [ground_two hm]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : ground L H t N)
  have he := ht.norm v.val
  rw [h _ v.property,norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (fun e => hv (Subtype.ext e)))
    (he.trans (one_mul _).symm)


variable {R : ℝ}

theorem translated_hop (hm : L*H = 2*N) (t : Twist) (i j : Orb (Cell L H))
    (a : _root_.FCI.Frame.Site) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u v : ground L H t N,
      ⟪Bose.lower i u.val,Bose.lower j v.val⟫_ℂ =
        c * ⟪Bose.lower (shiftCell (cellOf L H (2 • a)) i) u.val,
          Bose.lower (shiftCell (cellOf L H (2 • a)) j) v.val⟫_ℂ := by
  obtain ⟨T,f,ht,z,hz,h⟩ := scalar_shift hm t a
  let U : Space L H →ₗᵢ[ℂ] Space L H := ⟨T,ht.norm⟩
  have hi (v w) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ := U.inner_map_map v w
  refine ⟨conj (f i)*f j,by simp [ht.phase],fun u v => ?_⟩
  have he : ⟪Bose.lower i (T u.val),Bose.lower j (T v.val)⟫_ℂ = ⟪Bose.lower i u.val,Bose.lower j v.val⟫_ℂ := by
    rw [h _ u.property,h _ v.property,map_smul,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_mul',hz]
    simp
  rw [← he,ht.step,ht.step,inner_smul_left,inner_smul_right,hi,mul_assoc]


end FCI.Bose.Net
