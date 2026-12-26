module

public import FCI.Minimum

/-!
# Norm control by absolute row sums, including adjoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : ℝ} {fs : List (ι → ℂ)} {f : ι → ℂ}

def boundedRows (M : ℝ) (fs : List (ι → ℂ)) : Prop :=
  ∀ f ∈ fs, ∑ i, ‖f i‖ ≤ M

omit [DecidableEq ι] in
theorem boundedRows.tail (h : boundedRows M (f::fs)) : boundedRows M fs :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

omit [DecidableEq ι] in
theorem boundedRows.head (h : boundedRows M (f::fs)) : ∑ i, ‖f i‖ ≤ M :=
  h f (by simp)

theorem l1_mode (h : ∑ i, ‖f i‖ ≤ M) (v : State ι) : ‖mode f v‖ ≤ M * ‖v‖ := by
  rw [mode_apply]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ann_contract _ _) (norm_nonneg _)

theorem adj_bound {A : Op ι} (h : ∀ v, ‖A v‖ ≤ M * ‖v‖) (v : State ι) :
    ‖LinearMap.adjoint A v‖ ≤ M * ‖v‖ := by
  let u := LinearMap.adjoint A v
  by_cases he : u = 0
  · have hh := h v
    change ‖u‖ ≤ _
    rw [he,norm_zero]
    exact (norm_nonneg _).trans hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  calc
    ‖u‖ * ‖u‖ = ‖⟪u, LinearMap.adjoint A v⟫_ℂ‖ := by
      change _ = ‖⟪u,u⟫_ℂ‖
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
    _ = ‖⟪A u,v⟫_ℂ‖ := by rw [LinearMap.adjoint_inner_right]
    _ ≤ (M * ‖u‖)*‖v‖ := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h u) (norm_nonneg _))
    _ = _ := by ring

theorem l1_adj (h : ∑ i, ‖f i‖ ≤ M) (v : State ι) :
    ‖LinearMap.adjoint (mode f) v‖ ≤ M * ‖v‖ :=
  adj_bound (l1_mode h) v

theorem boundedRows.norm (h : boundedRows M fs) (hm : 0 ≤ M) (v : State ι) :
    ‖word fs v‖ ≤ M^fs.length * ‖v‖ := by
  induction fs with
  | nil => simp [word]
  | cons f fs ih =>
    rw [word,LinearMap.comp_apply,List.length_cons,pow_succ',mul_assoc]
    exact (l1_mode h.head _).trans (mul_le_mul_of_nonneg_left (ih h.tail) hm)

theorem boundedRows.adj (h : boundedRows M fs) (hm : 0 ≤ M) (v : State ι) :
    ‖LinearMap.adjoint (word fs) v‖ ≤ M^fs.length * ‖v‖ :=
  adj_bound (h.norm hm) v

theorem CompleteTest.contract {D : Op ι} {c τ : ℝ} (h : CompleteTest D c τ) (ht : 0 ≤ τ)
    (v : State ι) : ‖miss D c v‖ ≤ ‖v‖ := by
  nlinarith [h v,mul_nonneg ht (sq_nonneg ‖D v‖),norm_nonneg ‖miss D c v‖,norm_nonneg v]

theorem mode_word (f : ι → ℂ) (fs : List (ι → ℂ)) (v : State ι) :
    mode f (word fs v) = (-1:ℂ)^fs.length • word fs (mode f v) := by
  induction fs with
  | nil => simp [word]
  | cons g gs ih =>
    rw [word,LinearMap.comp_apply,mode_mode,ih,map_smul,LinearMap.comp_apply,List.length_cons,
      pow_succ',mul_smul,neg_one_smul]

theorem norm_mode_word (f : ι → ℂ) (fs : List (ι → ℂ)) (v : State ι) :
    ‖mode f (word fs v)‖ = ‖word fs (mode f v)‖ := by
  simp [mode_word,norm_smul]

theorem words (fs gs : List (ι → ℂ)) (v : State ι) :
    word fs (word gs v) = ((-1:ℂ)^gs.length)^fs.length • word gs (word fs v) := by
  induction fs with
  | nil => simp [word]
  | cons f fs ih =>
    rw [word,LinearMap.comp_apply,ih,map_smul,mode_word,List.length_cons,pow_succ,mul_smul]
    rfl

theorem norm_words (fs gs : List (ι → ℂ)) (v : State ι) :
    ‖word fs (word gs v)‖ = ‖word gs (word fs v)‖ := by
  rw [words,norm_smul]
  simp

end FCI.Fock
