module

public import FCI.FockSplit
public import FCI.ModeTerms

/-!
# The graded inclusion of a subsystem, independent of mode ordering
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Fibres
open Box Cooling
variable {f : ι ↪ κ} (p : Fibres f) {A : BOp ι} {T : Finset ι} {d : ℤ}

def Copies (X : Op ι) (Y : Op κ) := ∀ t v, p.read t (Y v) = X (p.read t v)

theorem body_lift {X : Op ι} (h : Body T d X) :
    ∃ Y : Op κ, Body (T.map f) d Y ∧ p.Copies X Y := by
  induction h with
  | zero => exact ⟨_,.zero _,fun _ _ => by simp⟩
  | one => exact ⟨_,.one,fun _ _ => rfl⟩
  | lower hi => exact ⟨_,.lower ((mem_map' f).mpr hi),fun t v => p.lower t _ v⟩
  | raise hi => exact ⟨_,.raise ((mem_map' f).mpr hi),fun t v => p.raise t _ v⟩
  | smul c _ ih =>
    obtain ⟨Y,hY,he⟩ := ih
    exact ⟨_,.smul c hY,fun t v => by rw [LinearMap.smul_apply,map_smul,he,LinearMap.smul_apply]⟩
  | add _ _ ih ig =>
    obtain ⟨Y,hY,he⟩ := ih
    obtain ⟨Z,hZ,hk⟩ := ig
    exact ⟨_,.add hY hZ,fun t v => by rw [LinearMap.add_apply,map_add,he,hk,LinearMap.add_apply]⟩
  | comp _ _ ih ig =>
    obtain ⟨Y,hY,he⟩ := ih
    obtain ⟨Z,hZ,hk⟩ := ig
    exact ⟨_,.comp hY hZ,fun t v => by rw [LinearMap.comp_apply,he,hk,LinearMap.comp_apply]⟩

theorem lift_exists (X : Op ι) : ∃ Y : Op κ, p.Copies X Y := by
  choose F _ h using fun s t : Finset ι => p.body_lift (Body.unit s t)
  refine ⟨∑ t, ∑ s, X (atom t) s • F s t,fun j v => ?_⟩
  unfold Copies at h
  conv_rhs => rw [matrix_expansion X]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,h]

theorem ext {v w : State κ} (he : ∀ t, p.read t v = p.read t w) : v = w := by
  apply ext_inner_left ℂ
  intro u
  rw [← p.inner u v,← p.inner u w]
  exact sum_congr rfl fun t _ => by rw [he]

def liftOp (X : BOp ι) : BOp κ := boundedOp (p.lift_exists X.toLinearMap).choose

theorem read_lift (X : BOp ι) (j : p.J) (v : State κ) :
    p.read j (p.liftOp X v) = X (p.read j v) := (p.lift_exists X.toLinearMap).choose_spec j v

def includeOp : BOp ι →ₐ[ℂ] BOp κ where
  toFun := p.liftOp
  map_zero' := by
    apply ContinuousLinearMap.ext; intro v; apply p.ext; intro t
    rw [read_lift,zero_apply,zero_apply,map_zero]
  map_one' := by
    apply ContinuousLinearMap.ext; intro v; apply p.ext; intro t
    rw [read_lift,one_apply_eq_self,one_apply_eq_self]
  map_add' X Y := by
    apply ContinuousLinearMap.ext; intro v; apply p.ext; intro t
    rw [read_lift,add_apply,add_apply,map_add,read_lift,read_lift]
  map_mul' X Y := by
    apply ContinuousLinearMap.ext; intro v; apply p.ext; intro t
    rw [read_lift,mul_apply_eq_comp,mul_apply_eq_comp,read_lift,read_lift]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext; intro v; apply p.ext; intro t
    rw [read_lift,smul_apply,smul_apply,map_smul,one_apply_eq_self,one_apply_eq_self]

theorem read_include (X : BOp ι) (j : p.J) (v : State κ) :
    p.read j (p.includeOp X v) = X (p.read j v) := p.read_lift X j v

theorem support (h : Supported T d A) : Supported (T.map f) d (p.includeOp A) := by
  obtain ⟨Y,hY,he⟩ := p.body_lift h
  have heq : (p.includeOp A).toLinearMap = Y := by
    apply LinearMap.ext
    intro v
    exact p.ext fun t => (p.read_include _ t v).trans (he t v).symm
  rwa [Supported,heq]

theorem lower_op (i : ι) : p.includeOp (boundedOp (ann i)) = boundedOp (ann (f i)) :=
  ContinuousLinearMap.ext fun v => p.ext fun t => (p.read_include _ t v).trans (p.lower t i v).symm

theorem include_star (X : BOp ι) : p.includeOp (star X) = star (p.includeOp X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint (p.includeOp X),
    ContinuousLinearMap.adjoint_inner_right,← p.inner,← p.inner (p.includeOp X w)]
  exact sum_congr rfl fun t _ => by
    rw [read_include,read_include,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]

theorem norm_sq (v : State κ) : ∑ t, ‖p.read t v‖^2 = ‖v‖^2 := by
  have he := congrArg Complex.re (p.inner v v)
  rw [Complex.re_sum] at he
  have h {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (w : E) :
      (⟪w,w⟫_ℂ).re = ‖w‖^2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  simpa only [h] using he

theorem contract (X : BOp ι) : ‖p.includeOp X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [← p.norm_sq,mul_pow,← p.norm_sq v,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [read_include,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) _

end Fibres

end FCI.Fock
