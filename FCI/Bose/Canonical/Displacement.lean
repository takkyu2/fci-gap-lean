module

public import FCI.Bose.Canonical.Single
public import FCI.Bose.Canonical.Double

/-!
# One-contraction integral in the normalized displacement variable
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

theorem integral_large (f : ℂ → E) :
    ∫ z, f z = (2:ℝ) • ∫ u, f (large u) := by
  simp only [large,scaleArg,← Complex.real_smul]
  rw [Measure.integral_comp_smul,Complex.finrank_real_complex,Real.sq_sqrt (by norm_num),
    abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

omit [NormedSpace ℝ E] in
theorem integrable_large (hf : Integrable f) : Integrable (fun z => f (large z)) := by
  simp only [large,scaleArg,← Complex.real_smul]
  exact hf.comp_smul (by positivity)

end

variable [NeZero L] [NeZero H] (t : Twist) (v : Full L H K)

def averagedSingle (t : Twist) (v : Full L H K) (u : ℂ) :=
  ∫ x in dom L H, singlePlane t v x (x+large u)

theorem averagedSingle_int : Integrable (averagedSingle t v) := by
  obtain ⟨_,h⟩ := single_dom t v
  exact integrable_large (f := fun u => ∫ x in dom L H, singlePlane t v x (x+u))
    h.uncurry_int.integral_prod_right

theorem singleCost_plane :
    singleCost t v = 2 * weight^2 * (∫ u, averagedSingle t v u).re := by
  obtain ⟨_,hd⟩ := single_dom t v
  rw [singleCost,bracket,setIntegral_prod _ ((exchange_cont (basis_cont L H t)
    (probe_cont L H t) (removed_cont t v)).continuousOn.integrableOn_compact
    ((compact_dom L H).prod (compact_dom L H)))]
  have h (x : ℂ) :
      ∫ y in dom L H, exchange (basis L H t) (probe L H t) (removed t v) (x,y) =
      ∫ u, singlePlane t v x (x+u) := by
    rw [dom,fold_plane (2*L) H (hd.row_int x) (single_sum t v x),integral_add_left_eq_self]
  simp_rw [h]
  rw [integral_integral_swap (f := fun x u => singlePlane t v x (x+u))
    (show Integrable _ ((volume.restrict (dom L H)).prod volume) from hd.uncurry_int)]
  rw [integral_large (fun u => ∫ x in dom L H, singlePlane t v x (x+u)),
    Complex.real_smul,Complex.re_ofReal_mul]
  unfold averagedSingle
  ring

end FCI.Bose.Canonical
