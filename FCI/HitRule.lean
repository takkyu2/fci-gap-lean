module

public import FCI.AuxOperator
public import FCI.ConvexRule

/-!
# The same atomic rule works for every post-detection observable
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
open scoped InnerProductSpace
namespace FCI.Cooling

abbrev Channel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := Obs E →L[ℂ] Obs E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def pull (A : Obs E) : Channel E :=
  (ContinuousLinearMap.mul ℂ (Obs E) (star A)).comp ((ContinuousLinearMap.mul ℂ (Obs E)).flip A)

theorem pull_apply (A B : Obs E) : pull A B = star A * B * A := (mul_assoc _ _ _).symm

theorem pull_inner (A B : Obs E) (v w : E) :
    ⟪v,pull A B w⟫_ℂ = ⟪A v,B (A w)⟫_ℂ := by
  rw [pull_apply,mul_assoc,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem pull_cont [FiniteDimensional ℂ E] : Continuous (pull (E := E)) := by
  apply continuous_clm_apply.mpr
  intro A
  simp only [pull_apply]
  exact (continuous_id.star.mul continuous_const).mul continuous_id

theorem eval_rule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {f : ℂ → V} {D : Set ℂ}
    (hc : IsCompact D) (hf : Continuous f) {p : ι → ℂ} {w : ι → ℝ}
    (he : (∑ j, w j • f (p j)) = ∫ z in D, f z) (A : V →ₗ[ℂ] ℂ) :
    (∑ j, (w j:ℂ) * A (f (p j))) = ∫ z in D, A (f z) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let L := LinearMap.toContinuousLinearMap A
  have h := congrArg L he
  rw [← L.integral_comp_comm (hf.continuousOn.integrableOn_compact hc),map_sum] at h
  simp only [← Complex.coe_smul,map_smul,smul_eq_mul] at h
  exact h

end FCI.Cooling

namespace FCI.Box
open Cooling _root_.FCI.Frame Fock

variable {L H : ℕ}

def ruleData (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) : Channel (Space L H) :=
  (intensity i z : ℂ) • pull (detectorC t x i z)

theorem ruleData_cont (t : Twist) (x : Cell L H) (i : Kind) :
    Continuous (ruleData t x i) :=
  (Complex.continuous_ofReal.comp (intensity_cont i)).smul
    (pull_cont.comp (detector_cont t x i))

structure Atoms (t : Twist) (x : Cell L H) (i : Kind) where
  I : Type
  finite : Fintype I
  z : I → ℂ
  w : I → ℝ
  inside : ∀ j, z j ∈ tile 1 1 0
  pos : ∀ j, 0 ≤ w j
  mass : ∑ j, w j = π
  correct : (∑ j, w j • ruleData t x i (z j)) = ∫ z in tile 1 1 0, ruleData t x i z

attribute [instance] Atoms.finite

theorem atomic_exists (t : Twist) (x : Cell L H) (i : Kind) : Nonempty (Atoms t x i) := by
  have hm : volume.real (tile 1 1 0) = π := by rw [_root_.FCI.Frame.area]; simp
  have hn : volume (tile 1 1 0) ≠ 0 := by
    intro h
    simp [Measure.real,h,pi_ne_zero.symm] at hm
  obtain ⟨I,hI,z,w,hz,hw,hs,he⟩ :=
    positive_rule (V := Channel (Space L H)) (f := ruleData t x i) (compact_tile ..) hn (ruleData_cont t x i)
  exact ⟨I,hI,z,w,hz,hw,hs.trans hm,he⟩

variable {t : Twist} {x : Cell L H} {i : Kind}

def Atoms.price (p : Atoms t x i) (j : p.I) := p.w j * intensity i (p.z j)

theorem Atoms.price_nn (p : Atoms t x i) (j : p.I) : 0 ≤ p.price j :=
  mul_nonneg (p.pos j) (intensity_nn ..)

set_option maxHeartbeats 800000 in
theorem Atoms.inner (p : Atoms t x i) (B : EndC L H) (v w : Space L H) :
    (∑ j, (p.price j:ℂ) * ⟪hit t x i (p.z j) v,B (hit t x i (p.z j) w)⟫_ℂ) =
      ∫ z in tile 1 1 0, (intensity i z:ℂ) * ⟪hit t x i z v,B (hit t x i z w)⟫_ℂ := by
  let A : Channel (Space L H) →ₗ[ℂ] ℂ :=
    { toFun := fun D => ⟪v,D B w⟫_ℂ
      map_add' := by intro a b; simp [inner_add_right]
      map_smul' := by intro c a; simp [inner_smul_right] }
  have h := eval_rule (V := Channel (Space L H)) (f := ruleData t x i)
    (p := p.z) (w := p.w) (compact_tile ..) (ruleData_cont t x i) p.correct A
  have ha (z : ℂ) : A (ruleData t x i z) =
      (intensity i z:ℂ) * ⟪hit t x i z v,B (hit t x i z w)⟫_ℂ := by
    change ⟪v,ruleData t x i z B w⟫_ℂ = _
    rw [ruleData,smul_apply,smul_apply,inner_smul_right,pull_inner]
    rfl
  simpa only [ha,price,Complex.ofReal_mul,mul_assoc] using h

end FCI.Box
