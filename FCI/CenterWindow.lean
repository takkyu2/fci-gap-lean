module

public import FCI.BottomProjector

/-!
# A displaced contour for the same three eigenvalues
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

def offset (A : Module.End ℂ (Space L H)) (a : ℝ) : Module.End ℂ (Space L H) :=
  A - (a:ℂ) • 1

theorem offset_smooth (hk : Smooth (fun t => matrixOf (K t))) {f : Twist → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    Smooth (fun t => matrixOf (offset (K t) (f t))) := by
  intro i j
  simp only [offset,matrixOf,map_sub,map_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hk i j).sub ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

/-- The comparison subspace need not be invariant under the Hamiltonian. -/
structure Slice (N : ℕ) (η δ : ℝ) (A : Module.End ℂ (Space L H)) (c : ℝ) : Prop where
  symm : A.IsSymmetric
  charge : Conserves A
  large : 3 < finrank ℂ (Space L H)
  bounds : ∃ V : Submodule ℂ (Space L H), V ≤ chargeSpace L H N ∧ finrank ℂ V = 3 ∧
    Band V (centered (boundedOp A) c) η δ

theorem slice (h : Island N η δ A) (hd : 3 < finrank ℂ (Space L H)) :
    ∃ c, Slice N η δ A c := by
  obtain ⟨c,hc⟩ := h.bounds
  exact ⟨c,h.self,h.charge,hd,hc⟩

namespace Slice

theorem levels (h : Slice N η δ A c) : Levels A c η δ := by
  obtain ⟨V,_,hr,hk⟩ := h.bounds
  refine Level.levels h.symm h.large hr (fun v => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · have he := hk.lower v
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]
  · have he := hk.upper v hv
    rw [centered_val] at he
    change Cooling.val (boundedOp A) v ≤ _
    linarith only [he]
  · have he := hk.outside v hv
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]

theorem window (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) : ∃ ha : (offset A a).IsSymmetric, Window ha (δ/2) := by
  obtain ⟨V,_,hr,hk⟩ := h.bounds
  have hb := (hk.shift hc (D := 3*δ/4+δ/8) (by linarith)).relax
    (show η+δ/16 ≤ δ/8 by linarith) le_rfl
  have hz := hb.cluster h.large hr
  rw [add_sub_cancel_right] at hz
  exact Cluster.window hz hd

theorem lowest (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) :
    Lowest A (contour (δ/2) (matrixOf (offset A a))) := by
  obtain ⟨hs,hw⟩ := h.window hd he hc
  refine ⟨h.symm,fun i => ?_⟩
  let b := h.symm.eigenvectorBasis rfl
  let e := h.symm.eigenvalues rfl i
  have hv : offset A a (b i) = ((e-a:ℝ):ℂ) • b i := by
    rw [offset,LinearMap.sub_apply,LinearMap.smul_apply,
      Complex.ofReal_sub,sub_smul]
    exact congrArg (fun x => x - (a:ℂ) • b i) (h.symm.apply_eigenvectorBasis rfl i)
  have hs := hw.select (half_pos hd) hv (b.orthonormal.ne_zero i)
  have hl := h.levels.edges h.symm i
  apply PiLp.ext
  intro j
  by_cases hi : i.rev.val < 3
  · have hp : |e-a| < δ/2 := by
      obtain ⟨h₁,h₂⟩ := hl.1 hi
      unfold e
      rw [abs_lt]
      constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]
    rw [ite_eq_left hp] at hs
    rw [ite_eq_left hi]
    exact congrFun hs j
  · have hp : ¬ |e-a| < δ/2 :=
      not_lt.mpr (le_trans (by unfold e; linarith [hl.2 (le_of_not_gt hi),(abs_le.mp hc).1] :
        δ/2 ≤ e-a) (le_abs_self _))
    rw [ite_eq_right hp] at hs
    rw [ite_eq_right hi]
    exact congrFun hs j

end Slice

end SpectralBand
end FCI.Box
