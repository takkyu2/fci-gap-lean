module

public import FCI.NearCentral

/-!
# An intertwining error with no term linear in the size of the step
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box.Mesh
open Cooling Fock

variable {L H : ℕ} {V W : Submodule ℂ (Space L H)} {D : Op (Orb (Cell L H))}
    {T : V →ₗ[ℂ] W} {A : EndC L H} {b δ η : ℝ}

theorem cross_inner (ha : star A = A) (hx : CrossTest V W A η) (hy : CrossTest W V A η)
    (v : V) (w : W) (hv : ‖v.val‖ ≤ 1) (hw : ‖w.val‖ ≤ 1) :
    ‖⟪(readout W A w).val,v.val⟫_ℂ-⟪w.val,(readout V A v).val⟫_ℂ‖ ≤ 2*η := by
  have he := hy w v hw hv
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm,
    symmetric_of_star ha,norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪w.val,A v.val⟫_ℂ _).trans
    ((add_le_add he (hx v w hv hw)).trans_eq (two_mul _).symm)

theorem CloseMap.link (h : CloseMap T b) (ha : ‖A‖ ≤ 1) (hs : star A = A)
    (hx : CrossTest V W A η) (hy : CrossTest W V A η)
    (hc : Central V A D δ) (hd : 0 ≤ δ) (hn : ∀ v, ‖D v‖ ≤ b*‖v‖)
    (hr : ∀ v, ‖(T v).val-v.val-D v.val‖ ≤ 2*b^2*‖v.val‖) :
    Link (E := ↥V) (F := ↥W) (readout V A) (readout W A) T (2*η + 24*b^2 + 2*δ) := by
  refine ⟨h.upper,h.lower,?_⟩
  intro v w hv hw
  let U := readout V A v
  let Z := readout W A w
  have hv' : ‖v.val‖ ≤ 1 := hv.le
  have hw' : ‖w.val‖ ≤ 1 := hw.le
  have ht (f : V) (g : W) (hf : ‖f.val‖ ≤ 1) (hg : ‖g.val‖ ≤ 1) :
      ‖⟪g.val,(T f).val-f.val-D f.val⟫_ℂ‖ ≤ 2*b^2 :=
    (norm_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
      ((hr _).trans (mul_le_of_le_one_right (by positivity) hf)))
  have he := ht v Z hv' ((readout_norm ha _).trans hw')
  have hj := ht U w ((readout_norm ha _).trans hv') hw'
  have h₁ := cross_inner hs hx hy v w hv' hw'
  have h₂ := h.central ha hc hd hn v w hv' hw'
  have HH := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add h₁ h₂)) ((norm_sub_le ..).trans (add_le_add he hj)))
  change ‖⟪Z.val,(T v).val⟫_ℂ-⟪w.val,(T U).val⟫_ℂ‖ ≤ _
  simp only [U,Z,inner_sub_right] at HH ⊢
  refine le_trans (le_of_eq ?_) (HH.trans_eq (by ring))
  congr 1
  abel

end FCI.Box.Mesh
