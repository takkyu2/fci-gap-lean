module

public import FCI.Bose.Pour.Swap
public import FCI.ClipWord

/-!
# Cutting hard-core annihilation products at the edge of a patch
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M d : ℝ} {fs ds : List (ι → ℂ)} {f : ι → ℂ} {B : Finset ι}

def chain : List (ι → ℂ) → Op ι
  | [] => LinearMap.id
  | v :: vs => (Bose.row v).comp (chain vs)

theorem row_l1 (h : ∑ i, ‖f i‖ ≤ M) (v : State ι) : ‖Bose.row f v‖ ≤ M * ‖v‖ :=
  (row_bound ..).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem chain_comm (fs : List (ι → ℂ)) (a : ι → ℂ) (v : State ι) :
    chain fs (Bose.row a v) = Bose.row a (chain fs v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [chain,LinearMap.comp_apply,LinearMap.comp_apply,ih,row_comm]

theorem chain_norm (h : boundedRows M fs) (hm : 0 ≤ M) (v : State ι) :
    ‖chain fs v‖ ≤ M^fs.length * ‖v‖ := by
  induction fs with
  | nil => simp [chain]
  | cons f fs ih =>
    rw [chain,LinearMap.comp_apply,List.length_cons,pow_succ',mul_assoc]
    exact (row_l1 h.head _).trans (mul_le_mul_of_nonneg_left (ih h.tail) hm)

theorem chain_adj (h : boundedRows M fs) (hm : 0 ≤ M) (v : State ι) :
    ‖LinearMap.adjoint (chain fs) v‖ ≤ M^fs.length * ‖v‖ :=
  adj_bound (chain_norm h hm) v

theorem row_erased (ht : ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    ‖Bose.row f v - Bose.row (eraseOn B f) v‖ ≤ d * ‖v‖ := by
  have he : Bose.row (fun i => f i - eraseOn B f i) = Bose.row f - Bose.row (eraseOn B f) := by
    simp only [Bose.row,sub_smul,sum_sub_distrib]
  rw [← LinearMap.sub_apply,← he]
  exact row_l1 (erased_norm ht) _

theorem chain_difference (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    ‖chain fs v - chain (clipRows B fs) v‖ ≤ wordPrice M fs.length * d * ‖v‖ := by
  have hp := zero_le_one.trans hm
  induction fs with
  | nil => simp [clipRows,chain,wordPrice]
  | cons f fs ih =>
    have h := ih ha.tail (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    have hn := chain_norm (ha.tail.clip B) hp v
    rw [show (clipRows B fs).length = fs.length by simp [clipRows]] at hn
    have h₁ := (row_l1 ha.head _).trans (mul_le_mul_of_nonneg_left h hp)
    have h₂ := (row_erased (hb f (by simp)) _).trans (mul_le_mul_of_nonneg_left hn hd)
    rw [show clipRows B (f::fs) = eraseOn B f :: clipRows B fs from rfl,
      chain,chain,LinearMap.comp_apply,LinearMap.comp_apply,List.length_cons]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (Bose.row f (chain (clipRows B fs) v)) _).trans
    rw [← map_sub]
    exact (add_le_add h₁ h₂).trans (price_succ hm _ _ _ hd (norm_nonneg _))

theorem chain_square (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    |‖chain fs v‖^2 - ‖chain (clipRows B fs) v‖^2| ≤ clipPrice M * d * ‖v‖^2 := by
  have hp := zero_le_one.trans hm
  have h₁ := (chain_difference hm hd ha hb v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_bound hm hl) hd) (norm_nonneg _))
  have h₂ := chain_norm (ha.clip B) hp v
  rw [show (clipRows B fs).length = fs.length by simp [clipRows]] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm hl) (norm_nonneg v)
  apply (sq_change _ _).trans
  exact (mul_le_mul h₁ (add_le_add ((chain_norm ha hp v).trans h₃) (h₂.trans h₃))
    (by positivity) (le_trans (norm_nonneg _) h₁)).trans_eq (by unfold clipPrice; ring)

end FCI.Bose.Pour
