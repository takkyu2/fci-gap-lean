module

public import FCI.CenterWindow
public import FCI.SpectralMean

/-!
# Charge and rank of the actual eigenspace from the variational subspace
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


open Flow

structure Physical (N : ℕ) (η δ : ℝ) (A : Module.End ℂ (Space L H))
    (P : Matrix (Config L H) (Config L H) ℂ) : Prop extends Lowest A P where
  data : ∃ c, Slice N η δ A c
  adj : Pᴴ = P
  idem : P * P = P
  rank : finrank ℂ (LinearMap.range P.toEuclideanLin) = 3
  sector : ∀ v, P.toEuclideanLin v ∈ chargeSpace L H N

theorem Slice.physical (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) :
    Physical N η δ A (contour (δ/2) (matrixOf (offset A a))) := by
  obtain ⟨ha,hw⟩ := h.window hd he hc
  obtain ⟨V,hv,hr,hb⟩ := h.bounds
  let P := contour (δ/2) (matrixOf (offset A a))
  let Q := P.toEuclideanLin
  have hg := half_pos hd
  have hu (v) (hi : v ∈ V) (hn : v ≠ 0) : form (offset A a) v < δ/2*‖v‖^2 := by
    have hh := (hb.shift hc (D := 0) (by linarith)).upper v hi
    exact lt_of_le_of_lt hh (mul_lt_mul_of_pos_right (by linarith) (pow_pos (norm_pos_iff.mpr hn) _))
  refine ⟨h.lowest hd he hc,⟨c,h⟩,hw.adj hg,hw.idem hg,?_,?_⟩
  · have hi : Function.Injective (Q.comp V.subtype) := fun v w eq =>
      Subtype.ext (hw.injOn hg hu v.property w.property eq)
    have hl : LinearMap.range (Q.comp V.subtype) ≤ LinearMap.range Q := by
      rintro _ ⟨w,rfl⟩
      exact ⟨w.val,rfl⟩
    have hl' := Submodule.finrank_mono hl
    rw [LinearMap.finrank_range_of_inj hi,hr] at hl'
    exact le_antisymm (hw.rank hg) hl'
  · intro v
    obtain ⟨w,hw',hh⟩ := hw.surjOn hg hr hu v
    have hz : Conserves (1 : Module.End ℂ (Space L H)) := fun _ => rfl
    have hq := hw.preserves hg (h.charge.sub (hz.smul (a:ℂ)))
    rw [← hh]
    exact hq.sector N w (hv hw')

theorem Physical.positive (h : Physical N η δ A P) : 0 < P.trace.re := by
  obtain ⟨c,hc⟩ := h.data
  exact h.toLowest.positive hc.levels

theorem Physical.fix (h : Physical N η δ A P) {v : Space L H}
    (hv : v ∈ LinearMap.range P.toEuclideanLin) : P.toEuclideanLin v = v := by
  obtain ⟨w,rfl⟩ := hv
  have hi : (P*P).toEuclideanLin = P.toEuclideanLin.comp P.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  exact LinearMap.congr_fun (hi.symm.trans (congrArg Matrix.toEuclideanLin h.idem)) w

end SpectralBand
end FCI.Box
