module

public import FCI.MissSquare

/-!
# Clipping a word of physical rows by a set of orbitals
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M d : ℝ} {fs : List (ι → ℂ)} {f : ι → ℂ} {B : Finset ι}

def eraseOn (B : Finset ι) (f : ι → ℂ) (i : ι) := if i ∈ B then 0 else f i

def clipRows (B : Finset ι) (fs : List (ι → ℂ)) := fs.map (eraseOn B)

omit [Fintype ι] in
theorem clip_zero (f : ι → ℂ) (hf : f ∈ clipRows B fs) (i : ι) (hi : i ∈ B) : f i = 0 := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
  exact ite_eq_left hi

theorem boundedRows.clip (B : Finset ι) (ha : boundedRows M fs) : boundedRows M (clipRows B fs) := by
  intro h hh
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
  apply le_trans _ (ha g hg)
  exact sum_le_sum fun i _ => by by_cases hi : i ∈ B <;> simp [eraseOn,hi]

theorem erased_norm (ht : ∑ i ∈ B, ‖f i‖ ≤ d) :
    ∑ i, ‖f i - eraseOn B f i‖ ≤ d := by
  rw [← sum_add_sum_compl B]
  have he : ∑ i ∈ B, ‖f i - eraseOn B f i‖ = ∑ i ∈ B, ‖f i‖ :=
    sum_congr rfl fun i hi => by simp [eraseOn,hi]
  rw [he]
  rw [sum_eq_zero (s := Bᶜ) (fun i hi => by simp [eraseOn,mem_compl.mp hi]),add_zero]
  exact ht

theorem erased_mode (ht : ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    ‖mode f v - mode (eraseOn B f) v‖ ≤ d * ‖v‖ := by
  have he : mode (fun i => f i - eraseOn B f i) = mode f - mode (eraseOn B f) := by
    simp only [mode,sub_smul,sum_sub_distrib]
  rw [← LinearMap.sub_apply,← he]
  exact l1_mode (erased_norm ht) _

theorem clipped_difference (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    ‖word fs v - word (clipRows B fs) v‖ ≤ wordPrice M fs.length * d * ‖v‖ := by
  have hp := zero_le_one.trans hm
  induction fs with
  | nil => simp [clipRows,word,wordPrice]
  | cons f fs ih =>
    have h := ih ha.tail (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    have hn := (ha.tail.clip B).norm hp v
    rw [show (clipRows B fs).length = fs.length by simp [clipRows]] at hn
    have h₁ := (l1_mode ha.head _).trans (mul_le_mul_of_nonneg_left h hp)
    have h₂ := (erased_mode (hb f (by simp)) _).trans (mul_le_mul_of_nonneg_left hn hd)
    rw [show clipRows B (f::fs) = eraseOn B f :: clipRows B fs from rfl,
      word,word,LinearMap.comp_apply,LinearMap.comp_apply,List.length_cons]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (mode f (word (clipRows B fs) v)) _).trans
    rw [← map_sub]
    exact (add_le_add h₁ h₂).trans (price_succ hm _ _ _ hd (norm_nonneg _))

def clipPrice (M : ℝ) := wordPrice M 4 * (2*M^4)

theorem clipPrice_nn (hm : 0 ≤ M) : 0 ≤ clipPrice M :=
  mul_nonneg (price_nn _ hm) (by positivity)

theorem clipped_square (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d) (v : State ι) :
    |‖word fs v‖^2 - ‖word (clipRows B fs) v‖^2| ≤ clipPrice M * d * ‖v‖^2 := by
  have hp := zero_le_one.trans hm
  have h₁ := (clipped_difference hm hd ha hb v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_bound hm hl) hd) (norm_nonneg _))
  have h₂ := (ha.clip B).norm hp v
  rw [show (clipRows B fs).length = fs.length by simp [clipRows]] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm hl) (norm_nonneg v)
  apply (sq_change _ _).trans
  exact (mul_le_mul h₁ (add_le_add ((ha.norm hp v).trans h₃) (h₂.trans h₃))
    (by positivity) (le_trans (norm_nonneg _) h₁)).trans_eq (by unfold clipPrice; ring)

end FCI.Fock
