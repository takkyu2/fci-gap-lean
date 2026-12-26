module

public import FCI.Window

/-!
# Range, symmetries and subspace transport of the spectral projection
-/

@[expose] public section
noncomputable section
open Module Matrix
namespace FCI.Level
open Box Fock Berry

variable {L H : ℕ} {K : Module.End ℂ (Space L H)} {ha : K.IsSymmetric} {R : ℝ}

theorem Window.commutes (h : Window ha R) (hr : 0 < R)
    {B : Module.End ℂ (Space L H)} (hb : ∀ v, B (K v) = K (B v)) (x : Space L H) :
    B ((contour R (matrixOf K)).toEuclideanLin x) =
    (contour R (matrixOf K)).toEuclideanLin (B x) := by
  let Q := (contour R (matrixOf K)).toEuclideanLin
  let b := ha.eigenvectorBasis rfl
  suffices B.comp Q = Q.comp B from LinearMap.congr_fun this x
  apply b.toBasis.ext
  intro i
  change B (Q (b i)) = Q (B (b i))
  have he : (matrixOf K) *ᵥ ⇑(B (b i)) = (ha.eigenvalues rfl i:ℂ) • ⇑(B (b i)) := by
    rw [matrixOf_apply,← hb,ha.apply_eigenvectorBasis rfl,map_smul]
    rfl
  have hc := h.separated.eigen hr.le he (h.off i)
  rw [Complex.norm_real,Real.norm_eq_abs] at hc
  rw [show Q (b i) = if i.rev.val < 3 then b i else 0 from h.action hr i]
  split
  next hi =>
    rw [ite_eq_left ((h i).1 hi)] at hc
    exact PiLp.ext (congrFun hc.symm)
  next hi =>
    rw [ite_eq_right (not_lt.mpr (((h i).2 (le_of_not_gt hi)).le.trans (le_abs_self _)))] at hc
    rw [map_zero]
    exact PiLp.ext (congrFun hc.symm)

theorem Window.preserves (h : Window ha R) (hr : 0 < R) (hc : Conserves K) :
    Conserves (contour R (matrixOf K)).toEuclideanLin := h.commutes hr hc

theorem Window.select (h : Window ha R) (hr : 0 < R) {v : Space L H} {a : ℝ}
    (hv : K v = (a:ℂ) • v) (hne : v ≠ 0) :
    contour R (matrixOf K) *ᵥ ⇑v = if |a| < R then ⇑v else 0 := by
  have he : matrixOf K *ᵥ ⇑v = (a:ℂ) • ⇑v := by rw [matrixOf_apply,hv]; rfl
  have hn : ‖(a:ℂ)‖ ≠ R := by
    intro hx
    have hu := mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (h.separated _ hx))
    apply hne
    apply PiLp.ext
    apply congrFun
    apply hu
    rw [pencil,sub_mulVec,smul_mulVec,one_mulVec,he,sub_self]
    exact (mulVec_zero _).symm
  rw [h.separated.eigen hr.le he hn,Complex.norm_real,Real.norm_eq_abs]

theorem Window.injOn (h : Window ha R) (hr : 0 < R)
    {W : Submodule ℂ (Space L H)} (hu : ∀ v ∈ W, v ≠ 0 → form K v < R*‖v‖^2) :
    Set.InjOn (contour R (matrixOf K)).toEuclideanLin W := by
  intro v hv w hw he
  by_contra hn
  apply (hu (v-w) (W.sub_mem hv hw) (sub_ne_zero.mpr hn)).not_ge
  exact h.cost hr _ (by rw [map_sub,he,sub_self])

theorem Window.surjOn (h : Window ha R) (hr : 0 < R)
    {W : Submodule ℂ (Space L H)} (hw : finrank ℂ W = 3)
    (hu : ∀ v ∈ W, v ≠ 0 → form K v < R*‖v‖^2) :
    let Q := (contour R (matrixOf K)).toEuclideanLin
    ∀ v, ∃ w ∈ W, Q w = Q v := by
  let Q := (contour R (matrixOf K)).toEuclideanLin
  have hi : Function.Injective (Q.comp W.subtype) := fun v w he =>
    Subtype.ext (h.injOn hr hu v.property w.property he)
  have he : LinearMap.range (Q.comp W.subtype) = LinearMap.range Q := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩
      exact ⟨w.val,rfl⟩
    · rw [LinearMap.finrank_range_of_inj hi,hw]
      exact h.rank hr
  intro _ v
  have hn : Q v ∈ LinearMap.range (Q.comp W.subtype) := he.symm ▸ LinearMap.mem_range_self Q v
  obtain ⟨w,hw'⟩ := hn
  exact ⟨w.val,w.property,hw'⟩

end FCI.Level
