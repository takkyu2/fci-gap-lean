module

public import FCI.Bose.Net.Scalar
public import FCI.ScalarShift

/-!
# Monomial action on the spin occupation basis without permutation signs
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def permute (σ : Equiv.Perm ι) : Op ι where
  toFun v := WithLp.toLp 2 (fun s => v (s.map σ.toEmbedding))
  map_add' := by intros; apply PiLp.ext; intro s; rfl
  map_smul' := by intros; apply PiLp.ext; intro s; rfl

theorem permute_at (σ : Equiv.Perm ι) (v : State ι) (s : Finset ι) :
    permute σ v s = v (s.map σ.toEmbedding) := rfl

theorem permute_lower (σ : Equiv.Perm ι) (k : ι) (v : State ι) :
    lower k (permute σ v) = permute σ (lower (σ k) v) := by
  apply PiLp.ext
  intro s
  rw [lower_at,permute_at,permute_at,lower_at]
  simp [map_insert]

theorem permute_norm (σ : Equiv.Perm ι) (v : State ι) : ‖permute σ v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,permute_at]
  exact Equiv.sum_comp σ.finsetCongr (fun s => ‖v s‖^2)

theorem multiply_lower (u : ι → ℂ) (k : ι) (v : State ι) :
    lower k (multiply u v) = u k • multiply u (lower k v) := by
  apply PiLp.ext
  intro s
  by_cases h : k ∈ s
  · simp [lower_at,multiply_at,h]
  · simp only [lower_at,multiply_at,ite_eq_right h,PiLp.smul_apply,smul_eq_mul,prod_insert h]
    ring

structure Implements (T : Op ι) (σ : Equiv.Perm ι) (u : ι → ℂ) : Prop where
  norm : ∀ v, ‖T v‖ = ‖v‖
  phase : ∀ i, ‖u i‖ = 1
  step : ∀ i v, lower i (T v) = u i • T (lower (σ i) v)

theorem monomial (σ : Equiv.Perm ι) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    ∃ T : Op ι, Implements T σ u := by
  let T := permute σ
  have ht := permute_norm σ
  have ha := permute_lower σ
  refine ⟨(multiply u).comp T,fun v => ?_,hu,fun i v => ?_⟩
  · rw [LinearMap.comp_apply,multiply_norm hu,ht]
  · rw [LinearMap.comp_apply,multiply_lower,ha,LinearMap.comp_apply]

variable {T : Op ι} {σ : Equiv.Perm ι} {u : ι → ℂ}

theorem charge_inner (v w : State ι) :
    ⟪v, charge ι w⟫_ℂ = ∑ i, ⟪lower i v,lower i w⟫_ℂ := by
  have he : charge ι w = ∑ i, occ i w := by
    simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
  rw [he,inner_sum]
  exact sum_congr rfl fun i _ => by rw [lower_inner,raise_lower]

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
    row f (T v) = a • T (row g v) := by
  rw [row_apply,row_apply,map_sum,smul_sum]
  apply Fintype.sum_equiv σ
  intro j
  rw [h.step,← mul_smul,he,mul_smul,map_smul]

theorem Implements.vacuum_phase {T : Op ι} {σ : Equiv.Perm ι} {u : ι → ℂ}
    (ht : Implements T σ u) : ∃ z : ℂ, ∀ v, Sector 0 v → T v = z • v := by
  have hv := mem_sector.mp (ht.conserves.sector 0 _ (mem_sector.mpr (vacuum_sector ι)))
  refine ⟨T (vacuum ι) ∅,fun v h => ?_⟩
  rw [h.as_vacuum,map_smul,smul_comm,hv.as_vacuum.symm]


end FCI.Bose.Net
