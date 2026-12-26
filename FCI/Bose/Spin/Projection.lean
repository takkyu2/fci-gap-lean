module

public import FCI.Bose.Spin.Slice

/-!
# The carried doublet projection is the spectral projection
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
open Flow.Resolution

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

open Berry Level
open scoped InnerProductSpace

omit [NeZero L] [NeZero H] in
theorem projected_val {v : Space L H} {d : ℝ} (h : A v = (d:ℂ) • v)
    (hc : Commute B A) :
    Cooling.val A (B v) = d*‖B v‖^2 := by
  rw [Cooling.val,← mul_apply_eq_comp,← hc.eq,mul_apply_eq_comp,h,map_smul,
    inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.re_ofReal_mul]
  change d * ((↑‖B v‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem Narrow.lowest (h : Narrow N δ η m A T) (hd : 2 < finrank ℂ (Space L H)) :
    Lowest A.toLinearMap (matrixOf T.starProjection.toLinearMap) := by
  let c := Net.pairMean T A
  have hg := h.gap
  have hs : Slice N η δ A.toLinearMap c :=
    ⟨to_symm hg.self,h.conserve,hd,T,h.sector,h.rank,hg.band⟩
  refine ⟨hs.symm,fun i => ?_⟩
  let v := hs.symm.eigenvectorBasis rfl i
  let d := hs.symm.eigenvalues rfl i
  have hv : A v = (d:ℂ) • v := hs.symm.apply_eigenvectorBasis rfl i
  have he := hs.levels.edges hs.symm i
  rw [matrixOf,LinearEquiv.apply_symm_apply]
  change T.starProjection v = if i.rev.val < 2 then v else 0
  have ht : η < δ := by linarith only [hg.thin,hg.positive]
  split
  next hi =>
    have hb : d < c+δ := lt_of_le_of_lt ((he.1 hi).2) (by linarith only [ht])
    have hh := hg.band.outside _ (Tᗮ.starProjection_apply_mem v)
    rw [centered_val,projected_val hv hg.complement] at hh
    have hz : Tᗮ.starProjection v = 0 := by
      by_contra hn
      have ht' := mul_lt_mul_of_pos_right hb (pow_pos (norm_pos_iff.mpr hn) 2)
      unfold c at ht'
      linarith only [hh,ht']
    rw [Submodule.starProjection_orthogonal_val] at hz
    exact (sub_eq_zero.mp hz).symm
  next hi =>
    have hb : c+η < d := lt_of_lt_of_le (by linarith only [ht]) (he.2 (le_of_not_gt hi))
    have hh := hg.band.upper _ (T.starProjection_apply_mem v)
    rw [centered_val,projected_val hv hg.comm] at hh
    by_contra hn
    have ht' := mul_lt_mul_of_pos_right hb (pow_pos (norm_pos_iff.mpr hn) 2)
    unfold c at ht'
    linarith only [hh,ht']

theorem Narrow.projector {P : Matrix (Config L H) (Config L H) ℂ}
    (h : Narrow N δ η m A T) (hd : 2 < finrank ℂ (Space L H)) (hp : Lowest A.toLinearMap P) :
    boundedOp P.toEuclideanLin = T.starProjection := by
  rw [hp.unique (h.lowest hd),matrixOf,LinearEquiv.apply_symm_apply]
  rfl
end

end FCI.Bose.Spin
