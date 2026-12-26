module

public import FCI.ExtendPath

/-!
# A common energy origin and two variational bounds for a band
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Module Level
variable {V T : Submodule ℂ E} {a η Δ : ℝ}

def centered (K : Obs E) (a : ℝ) := K - (a:ℂ) • 1

omit [FiniteDimensional ℂ E] in
theorem centered_val (K : Obs E) (a : ℝ) (v : E) :
    Cooling.val (centered K a) v = Cooling.val K v - a*‖v‖^2 := by
  rw [centered,val_sub,val_smul,val_one]

theorem centered_self (h : star K = K) (a : ℝ) : star (centered K a) = centered K a := by
  rw [centered,star_sub,star_smul,h,star_one,Complex.star_def,Complex.conj_ofReal]

structure Band (V : Submodule ℂ E) (A : Obs E) (η Δ : ℝ) : Prop where
  self : star A = A
  lower : ∀ v, -η * ‖v‖^2 ≤ Cooling.val A v
  upper : ∀ v ∈ V, Cooling.val A v ≤ η * ‖v‖^2
  outside : ∀ v ∈ Vᗮ, Δ * ‖v‖^2 ≤ Cooling.val A v

theorem Floor.band (h : Floor V Δ H) (hk : star K = K) (ha : Near H K a η) :
    Band V (centered K a) η (3*Δ/2-η) := by
  refine ⟨centered_self hk a,fun v => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · rw [centered_val]
    linarith only [(abs_le.mp (ha v)).1,h.positive v]
  · rw [centered_val]
    linarith only [(abs_le.mp (ha v)).2,h.val_zero hv]
  · rw [centered_val]
    linarith only [(abs_le.mp (ha v)).1,h.lower v hv]

theorem Band.cluster (h : Band V A η Δ) (hd : 3 < finrank ℂ E) (hr : finrank ℂ V = 3) :
    Cluster A.toLinearMap η (Δ-η) :=
  cluster_of_bounds (to_symm h.self) hd hr h.lower h.upper
    (by rw [sub_add_cancel]; exact h.outside)

theorem Band.restrict (h : Band V A η Δ) (hv : V ≤ T) (hd : 3 < finrank ℂ T)
    (hr : finrank ℂ V = 3) :
    Cluster (E := ↥T) (compress T A.toLinearMap) η (Δ-η) := by
  let U := LinearMap.range (Submodule.inclusion hv)
  have hu : finrank ℂ U = 3 :=
    (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hv)).trans hr
  refine cluster_of_bounds (compress_symm T (to_symm h.self)) hd hu ?_ ?_ ?_
  · intro v
    rw [form_compress]
    exact h.lower v.val
  · rintro v ⟨x,rfl⟩
    rw [form_compress]
    exact h.upper x.val x.property
  · intro v ho
    have he : v.val ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      exact (U.mem_orthogonal _).mp ho _ ⟨⟨w,hw⟩,rfl⟩
    rw [form_compress,sub_add_cancel]
    exact h.outside v.val he

def carried (U : Obs E) (V : Submodule ℂ E) :=
  LinearMap.range (U.toLinearMap.comp V.subtype)

theorem carried_rank (hu : U ∈ unitary (Obs E)) (V : Submodule ℂ E) :
    finrank ℂ (carried U V) = finrank ℂ V := by
  apply LinearMap.finrank_range_of_inj
  intro x y h
  apply Subtype.ext
  have he : U (x.val-y.val) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← unit_vec hu,he,norm_zero]))

theorem pull_val (U A : Obs E) (v : E) : Cooling.val (pull U A) v = Cooling.val A (U v) := by
  rw [Cooling.val,Cooling.val,pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem carried_ortho (U : Obs E) {v : E} (hv : v ∈ (carried U V)ᗮ) : star U v ∈ Vᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact ((carried U V).mem_orthogonal _).mp hv (U x) ⟨⟨x,hx⟩,rfl⟩

end FCI.Flow
