module

public import FCI.SwapModes

/-!
# Fock implementers of twisted permutations
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def multiply (u : ι → ℂ) : Op ι where
  toFun v := WithLp.toLp 2 (fun s => (∏ i ∈ s, u i) * v s)
  map_add' := by intros; apply PiLp.ext; intro s; simp [mul_add]
  map_smul' := by intros; apply PiLp.ext; intro s; simp [mul_left_comm]

theorem multiply_at (u : ι → ℂ) (v : State ι) (s : Finset ι) :
    multiply u v s = (∏ i ∈ s, u i) * v s := rfl

theorem multiply_ann (u : ι → ℂ) (k : ι) (v : State ι) :
    ann k (multiply u v) = u k • multiply u (ann k v) := by
  apply PiLp.ext
  intro s
  by_cases h : k ∈ s
  · simp [ann_at,multiply_at,h]
  · simp only [ann_at,multiply_at,ite_eq_right h,PiLp.smul_apply,smul_eq_mul,prod_insert h]
    ring

theorem multiply_norm {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (v : State ι) :
    ‖multiply u v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,multiply_at,norm_mul,norm_prod,hu,prod_const_one,one_mul]

structure Implements (T : Op ι) (σ : Equiv.Perm ι) (u : ι → ℂ) : Prop where
  norm : ∀ v, ‖T v‖ = ‖v‖
  phase : ∀ i, ‖u i‖ = 1
  step : ∀ i v, ann i (T v) = u i • T (ann (σ i) v)

theorem monomial (σ : Equiv.Perm ι) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    ∃ T : Op ι, Implements T σ u := by
  obtain ⟨T,ht,ha⟩ := implement σ
  refine ⟨(multiply u).comp T,fun v => ?_,hu,fun i v => ?_⟩
  · rw [LinearMap.comp_apply,multiply_norm hu,ht]
  · rw [LinearMap.comp_apply,multiply_ann,ha,LinearMap.comp_apply]

variable {T : Op ι} {σ : Equiv.Perm ι} {u : ι → ℂ}

theorem charge_inner (v w : State ι) :
    ⟪v, charge ι w⟫_ℂ = ∑ i, ⟪ann i v,ann i w⟫_ℂ := by
  have he : charge ι w = ∑ i, occ i w := by
    simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
  rw [he,inner_sum]
  exact sum_congr rfl fun i _ => (ann_inner i v (ann i w)).symm

theorem Implements.conserves (h : Implements T σ u) : Conserves T := by
  let f : State ι →ₗᵢ[ℂ] State ι := ⟨T,h.norm⟩
  have hu : Function.Surjective T := LinearMap.injective_iff_surjective.mp f.injective
  have hi (v w : State ι) : ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ := f.inner_map_map v w
  intro v
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := hu y
  rw [hi,charge_inner,charge_inner]
  apply Fintype.sum_equiv σ
  intro i
  rw [h.step,h.step,inner_smul_left,inner_smul_right,hi,← mul_assoc,
    Complex.conj_mul',h.phase]
  simp

theorem Implements.rows (h : Implements T σ u) {f g : ι → ℂ} {a : ℂ}
    (he : ∀ j, f j * u j = a * g (σ j)) (v : State ι) :
    mode f (T v) = a • T (mode g v) := by
  rw [mode_apply,mode_apply,map_sum,smul_sum]
  apply Fintype.sum_equiv σ
  intro j
  rw [h.step,← mul_smul,he,mul_smul,map_smul]

end FCI.Fock
