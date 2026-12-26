module

public import FCI.Dephase
public import FCI.FilterChange

/-!
# Separation of two compressions and the action of a filter
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering Module

variable {Δ : ℝ} {V : Submodule ℂ E}

def Separated (V : Submodule ℂ E) (Δ : ℝ) (H : Obs E) : Prop :=
  ∀ u ∈ V, ‖u‖ = 1 → ∀ v ∈ Vᗮ, ‖v‖ = 1 → Cooling.val H u + Δ ≤ Cooling.val H v

theorem Separated.diag (h : Separated V Δ H) : Separated V Δ (diagonal V H) := by
  intro u hu hnu v hv hnv
  rw [diagonal_val V H hu,← diagonal_ortho V,diagonal_val Vᗮ H hv]
  exact h u hu hnu v hv hnv

theorem Stable.expand (h : Stable V H) (he : star H = H) {x : E} (hx : x ∈ V) :
    ∃ (v : Fin (finrank ℂ V) → E) (a : Fin (finrank ℂ V) → ℂ)
      (d : Fin (finrank ℂ V) → ℝ),
      x = ∑ i, a i • v i ∧ ∀ i, v i ∈ V ∧ ‖v i‖ = 1 ∧ H (v i) = (d i:ℂ) • v i := by
  let hs := Level.compress_symm V (to_symm he)
  let b := hs.eigenvectorBasis rfl
  let y : V := ⟨x,hx⟩
  refine ⟨fun i => (b i).val,fun i => b.toBasis.repr y i,hs.eigenvalues rfl,?_,fun i =>
    ⟨(b i).property,b.orthonormal.1 i,?_⟩⟩
  · have heq := congrArg V.subtype (b.toBasis.sum_repr y)
    rw [map_sum] at heq
    simp only [map_smul] at heq
    exact heq.symm
  · have hi := congrArg Subtype.val (hs.apply_eigenvectorBasis rfl i)
    rw [Level.compress_apply (A := H.toLinearMap) h] at hi
    exact hi

omit [FiniteDimensional ℂ E] in
theorem eigen_val {x : E} {a : ℝ} (hx : H x = (a:ℂ) • x) (hn : ‖x‖ = 1) :
    Cooling.val H x = a := by
  rw [Cooling.val,hx,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  simp

theorem Separated.filtered_stable (h : Separated V Δ H) (b : Window Δ)
    (he : star H = H) (hi : Stable V H) (A : Obs E) : Stable V (filtered b H A) := by
  intro u hu
  rw [← V.orthogonal_orthogonal,Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨U,a,d,rfl,hu'⟩ := hi.expand he hu
  obtain ⟨T,c,e,rfl,hv'⟩ := (hi.ortho he).expand he hv
  rw [sum_inner]
  apply sum_eq_zero
  intro i _
  rw [inner_smul_left,map_sum,inner_sum]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro j _
  rw [map_smul,inner_smul_right]
  have hg := h (U j) (hu' j).1 (hu' j).2.1 (T i) (hv' i).1 (hv' i).2.1
  rw [eigen_val (hu' j).2.2 (hu' j).2.1,eigen_val (hv' i).2.2 (hv' i).2.1] at hg
  have hl : Δ ≤ |e i - d j| := le_trans (b := e i - d j) (by linarith only [hg]) (le_abs_self _)
  rw [filtered_off b he (hv' i).2.2 (hu' j).2.2 hl,mul_zero]

theorem Separated.filtered_dephased (h : Separated V Δ H) (b : Window Δ)
    (he : star H = H) (ha : star A = A) : off V (filtered b (diagonal V H) A) = 0 :=
  (h.diag.filtered_stable b (diagonal_self V he) (diagonal_stable V H) A).off_zero
    (filtered_self b (diagonal_self V he) ha)

theorem Separated.drift (h : Separated V Δ H) (b : Window Δ)
    (he : star H = H) (ha : star A = A) :
    ‖off V (filtered b H A)‖ ≤ 6*‖A‖*b.mass*‖off V H‖ := by
  have hl := off_norm V (filtered b H A - filtered b (diagonal V H) A)
  rw [map_sub,h.filtered_dephased b he ha,sub_zero] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left
    (filtered_change b he (diagonal_self V he) A) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  rw [off_apply]; ring

end FCI.Flow
