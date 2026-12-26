module

public import FCI.Bose.Spin.Fibres

/-!
# Support and norm estimates for replacing an entire spin patch
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Fock Cooling

section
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
  refine ⟨∑ t, ∑ s, X (Fock.atom t) s • F s t,fun j v => ?_⟩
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

theorem lower_op (i : ι) : p.includeOp (boundedOp (Bose.lower i)) = boundedOp (Bose.lower (f i)) :=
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
end

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Fibres
open Box Cooling
variable {f : ι ↪ κ} (p : Fibres f) {A : BOp ι} {T : Finset ι} {d : ℤ}

def column (v : State ι) (s : Finset ι) := (observe s).smulRight v

theorem column_apply (v : State ι) (s : Finset ι) (w : State ι) :
    column v s w = w s • v := rfl

theorem column_sum (v : State ι) (s : Finset ι) :
    column v s = ∑ t, v t • boundedOp (matrixUnit t s) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [column_apply]
  conv_lhs => rw [← Fock.atom_sum v,smul_sum]
  rw [sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_apply,smul_comm]
  congr 1
  apply PiLp.ext
  intro u
  simp [Fock.atom,boundedOp,unit_at]

def replace (v : State ι) (w : State κ) (s : Finset ι) :=
  p.includeOp (column v s) w

theorem read_replace (v : State ι) (w : State κ) (s : Finset ι) (j : p.J) :
    p.read j (p.replace v w s) = (p.read j w s) • v := by
  rw [replace,read_include,column_apply]

theorem replace_inner (v v' : State ι) (w w' : State κ) :
    ∑ s, ⟪p.replace v w s,p.replace v' w' s⟫_ℂ = ⟪w,w'⟫_ℂ * ⟪v,v'⟫_ℂ := by
  calc
    _ = ∑ s, ∑ j, ⟪p.read j (p.replace v w s),p.read j (p.replace v' w' s)⟫_ℂ :=
      sum_congr rfl fun s _ => (p.inner ..).symm
    _ = _ := by
      rw [sum_comm,← p.inner w w',sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [PiLp.inner_apply,sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [read_replace,read_replace,inner_smul_left,inner_smul_right,RCLike.inner_apply]
      ring

theorem replace_norm (v : State ι) (w : State κ) :
    ∑ s, ‖p.replace v w s‖^2 = ‖w‖^2*‖v‖^2 := by
  have he := p.replace_inner v v w w
  have h {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
      ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  simp only [h,← Complex.ofReal_sum,← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

theorem replace_in (X : BOp ι) (v : State ι) (w : State κ) (s : Finset ι) :
    p.includeOp X (p.replace v w s) = p.replace (X v) w s := by
  apply p.ext
  intro j
  rw [read_include,read_replace,map_smul,read_replace]

theorem replace_out {S : Finset κ} {Y : BOp κ} (h : Supported S 0 Y)
    (he : Disjoint S (univ.map f)) (v : State ι) (w : State κ) (s : Finset ι) :
    Y (p.replace v w s) = p.replace v (Y w) s := by
  unfold replace
  rw [column_sum,map_sum,sum_apply,sum_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  have ht : Supported univ ((s.card:ℤ)-t.card) (boundedOp (matrixUnit t s)) := Body.unit _ _
  rw [map_smul,smul_apply,map_smul,smul_apply,
    ← mul_apply_eq_comp,(h.commute (p.support ht) he).eq,
    mul_apply_eq_comp]

theorem inside_value (X : BOp ι) (v : State ι) {w : State κ} (hw : ‖w‖ = 1) :
    ∑ s, Cooling.val (p.includeOp X) (p.replace v w s) = Cooling.val X v := by
  simp only [Cooling.val,replace_in,← Complex.re_sum,replace_inner,
    inner_self_eq_norm_sq_to_K,hw,RCLike.ofReal_one,one_pow,one_mul]

theorem outside_value {S : Finset κ} {Y : BOp κ} (h : Supported S 0 Y)
    (he : Disjoint S (univ.map f)) {v : State ι} (hv : ‖v‖ = 1) (w : State κ) :
    ∑ s, Cooling.val Y (p.replace v w s) = Cooling.val Y w := by
  simp only [Cooling.val,replace_out p h he,← Complex.re_sum,replace_inner,
    inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,mul_one]

end Fibres
end

end FCI.Bose.Spin
