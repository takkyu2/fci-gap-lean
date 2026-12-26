module

public import FCI.Invariant

/-!
# Comparison at a maximum of the normed distance to a subspace
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {s t a : ℝ} {f : ℝ → X} {x : X} {g : ℝ → ℝ}

theorem contact (hf : HasDerivAt f x s) (hg : HasDerivAt g a s) (hs : 0 < s)
    (he : ∀ r ∈ Set.Ioo 0 s, g s - g r ≤ ‖f s - f r‖) : a ≤ ‖x‖ := by
  refine le_of_tendsto_of_tendsto (hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    (hf.tendsto_slope.norm.mono_left (nhdsLT_le_nhdsNE _)) ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with r hr
  rw [slope_comm g,slope_def_field,slope_comm f,slope_def_module,norm_smul,
    norm_inv,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr.2),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (he r hr) (by have := hr.2; positivity)

variable [FiniteDimensional ℂ X]

def error (S : Submodule ℂ X) (x : X) := infDist x S

theorem nearest (S : Submodule ℂ X) (x : X) :
    ∃ y ∈ S, error S x = ‖x-y‖ := by
  obtain ⟨y,hy,h⟩ := S.isClosed_of_finiteDimensional.exists_infDist_eq_dist S.nonempty x
  exact ⟨y,hy,h.trans (dist_eq_norm ..)⟩

omit [FiniteDimensional ℂ X] in
theorem error_le {S : Submodule ℂ X} {y : X} (x : X) (hy : y ∈ S) :
    error S x ≤ ‖x-y‖ := (infDist_le_dist_of_mem (s := (S : Set X)) hy).trans_eq (dist_eq_norm ..)

omit [FiniteDimensional ℂ X] in
theorem error_quotient (S : Submodule ℂ X) (x : X) : error S x = ‖S.mkQL x‖ :=
  (QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x).symm

theorem contact_error {S : Submodule ℂ X} {G : Obs X}
    (hf : HasDerivAt f x s) (hg : HasDerivAt g a s) (hs : 0 < s)
    (hi : ∀ v ∈ S, G v ∈ S) (hc : Contractive G)
    (eq : error S (f s) = g s) (he : ∀ r ∈ Set.Ioo 0 s, error S (f r) ≤ g r) :
    a ≤ ‖x - G (f s)‖ := by
  have hd := duhamel G s hf
  rw [sub_self,evolve_zero,one_apply_eq_self] at hd
  apply contact hd hg hs
  intro r hr
  rw [sub_self,evolve_zero,one_apply_eq_self,← eq,sub_le_iff_le_add]
  obtain ⟨y,hy,hy'⟩ := nearest S (f r)
  refine (error_le (f s) (evolve_invariant S.isClosed_of_finiteDimensional hi (s-r) hy)).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (evolve G (s-r) (f r)) _).trans
      (add_le_add le_rfl ?_))
  rw [← map_sub]
  exact (hc _ (sub_nonneg.mpr hr.2.le) _).trans (hy'.symm.le.trans (he r hr))

end FCI.Radius
