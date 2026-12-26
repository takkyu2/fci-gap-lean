module

public import FCI.Bose.Canonical.RelativeColumns
public import FCI.AnchorTerm

/-!
# Holomorphic dependence of all circle coefficients on an external variable
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

open MeasureTheory Hol
open Set (Icc)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem integral_diff {f : ℂ → ℝ → E} (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun z => f z x)) (a b : ℝ) :
    Differentiable ℂ (fun z => ∫ x in Icc a b, f z x) := by
  let S := Icc a b
  let μ := (volume : Measure ℝ).comap (Subtype.val : S → ℝ)
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = (volume : Measure ℝ).comap (Subtype.val : S → ℝ) from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_univ,Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  let F : C(ℂ × S,E) := ⟨fun p => f p.1 p.2.val,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have h := Hol.uniform F.curry.continuous (fun s => hd s.val)
  let A : C(S,E) →ₗ[ℂ] E := {
    toFun := fun g => ∫ s, g s ∂μ
    map_add' := fun g k => integral_add (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)) (k.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace k))
    map_smul' := fun c g => integral_smul c g }
  have ha (g : C(S,E)) : ‖A g‖ ≤ μ.real Set.univ * ‖g‖ := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => g.norm_coe_le_norm x)
  let B := A.mkContinuous _ ha
  have he (z : ℂ) : (∫ x in Icc a b, f z x) = B (F.curry z) :=
    (integral_subtype_comap measurableSet_Icc (f z)).symm
  simp_rw [he]
  exact B.differentiable.comp h

theorem coeff_diff {f : ℂ → ℂ → E} (hc : Continuous (Function.uncurry f))
    (ha : ∀ u, Differentiable ℂ (fun z => f z u))
    (hb : ∀ z, Differentiable ℂ (f z)) (n : ℕ) :
    Differentiable ℂ (fun z => tay (f z) n) := by
  let g (z : ℂ) (x : ℝ) := conj (circleMap 0 1 x)^n • f z (circleMap 0 1 x)
  have he (z : ℂ) : tay (f z) n = (2*π)⁻¹ • ∫ x in Icc 0 (2*π), g z x := by
    rw [← pick_one (hb z),circleAverage_def,intervalIntegral.integral_of_le (by positivity),
      integral_Icc_eq_integral_Ioc]
  simp_rw [he]
  have h : Continuous (Function.uncurry g) :=
    ((continuous_star.comp ((continuous_circleMap ..).comp continuous_snd)).pow n).smul
      (hc.comp (continuous_fst.prodMk ((continuous_circleMap ..).comp continuous_snd)))
  rw [show (fun z => (2*π)⁻¹ • ∫ x in Icc 0 (2*π), g z x) =
      (fun z => (((2*π)⁻¹:ℝ):ℂ) • ∫ x in Icc 0 (2*π), g z x) by simp only [Complex.coe_smul]]
  exact (integral_diff h (fun x => (ha _).const_smul _) _ _).const_smul _

theorem tay_shift_degree {f : ℂ → E} (hf : Differentiable ℂ f) (m n : ℕ) :
    tay (fun z => z^m • f z) (n+m) = tay f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : Differentiable ℂ (fun z => z^m • f z) := by fun_prop
    simp only [pow_succ',mul_smul,← Nat.add_assoc,tay_linear hd,ih]

end FCI.Bose.Canonical
