module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact positive quadrature for continuous finite-dimensional data

The number of atoms may depend on the box. Only the total mass is used
in locality estimates. No numerical quadrature error is introduced.
-/

@[expose] public section
noncomputable section
open Finset Module MeasureTheory
namespace FCI.Cooling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def weights (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}

instance (n : ℕ) : CompactSpace (weights n) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

def simplexSum (S : Set V) (n : ℕ) (x : (Fin n → S) × weights n) :=
  ∑ i, x.2.val i • (x.1 i).val

omit [FiniteDimensional ℝ V] in
theorem simplex_cont (S : Set V) (n : ℕ) : Continuous (simplexSum S n) := by
  unfold simplexSum
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

theorem hull_compact {S : Set V} (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp h
  have he : convexHull ℝ S = ⋃ n : Fin (finrank ℝ V+2), Set.range (simplexSum S n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hι,z,w,hz,hi,hw,h₁,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hn := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let n : Fin (finrank ℝ V+2) := ⟨Fintype.card ι,Nat.lt_succ_of_le hn⟩
      let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
      let y (i : Fin n.val) : S := ⟨z (e i),hz (Set.mem_range_self _)⟩
      let q : weights n.val := ⟨fun i => w (e i),⟨fun _ => (hw _).le,
        fun i => (single_le_sum (s := univ) (f := w) (fun j _ => (hw j).le)
          (mem_univ (e i))).trans_eq h₁⟩,(e.sum_comp w).trans h₁⟩
      exact Set.mem_iUnion.mpr ⟨n,(y,q),(e.sum_comp (fun i => w i • z i)).trans hx'⟩
    · intro hx
      obtain ⟨n,⟨z,w⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
        w.property.1.1 w.property.2 (fun i => (z i).property) rfl
  rw [he]
  exact isCompact_iUnion fun _ => isCompact_range (simplex_cont _ _)

theorem positive_rule {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {D : Set X}
    (hc : IsCompact D) (hm : μ D ≠ 0) {f : X → V} (hf : Continuous f) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → X) (w : ι → ℝ),
      (∀ i, z i ∈ D) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = μ.real D ∧
      (∑ i, w i • f (z i)) = ∫ x in D, f x ∂μ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hn := hc.measure_lt_top (μ := μ) |>.ne
  have h : (⨍ x in D, f x ∂μ) ∈ convexHull ℝ (f '' D) := by
    refine (convex_convexHull ..).set_average_mem (hull_compact (hc.image hf)).isClosed
      hm hn ?_ (hf.continuousOn.integrableOn_compact hc)
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  obtain ⟨ι,hι,w,y,hw,h₁,hy,h₂⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose z hz he using hy
  refine ⟨ι,hι,z,fun i => μ.real D * w i,hz,fun i => mul_nonneg measureReal_nonneg (hw i),
    by rw [← mul_sum,h₁,mul_one],?_⟩
  simp only [he,mul_smul,← smul_sum,h₂,measure_smul_setAverage f hn]

end FCI.Cooling
