module

public import FCI.Bose.Pour.Chain

/-!
# Cost of exchanging an arbitrary set of sites with a hard-core reservoir
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M d : ℝ} {fs ds : List (ι → ℂ)} {f : ι → ℂ} {B : Finset ι}

variable {J : Finset ι} {g : State ι}

theorem crossPatch_mode_out {f : ι → ℂ} (hf : ∀ i ∈ B, f i = 0) (t : Finset ι) (v g : State ι) :
    Bose.row f (crossPatch B t v g) = crossPatch B t (Bose.row f v) g := by
  rw [Bose.row_apply,Bose.row_apply,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply]
  by_cases hi : i ∈ B
  · rw [hf _ hi,zero_smul,zero_smul]
  · rw [crossPatch_out hi]

theorem crossPatch_mode_in {f : ι → ℂ} (hf : ∀ i ∉ B, f i = 0)
    (t : Finset ι) (v g : State ι) :
    Bose.row f (crossPatch B t v g) = crossPatch B t v (Bose.row f g) := by
  rw [Bose.row_apply,Bose.row_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : i ∈ B
  · rw [crossPatch_in hi]
  · rw [hf _ hi,zero_smul,zero_smul]

theorem crossPatch_word_out {fs : List (ι → ℂ)} (hf : ∀ f ∈ fs, ∀ i ∈ B, f i = 0)
    (t : Finset ι) (v g : State ι) :
    chain fs (crossPatch B t v g) = crossPatch B t (chain fs v) g := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [chain,LinearMap.comp_apply,ih (fun h hh => hf h (List.mem_cons_of_mem _ hh)),
      crossPatch_mode_out (hf f (by simp))]
    rfl

theorem crossPatch_word_in {fs : List (ι → ℂ)} (hf : ∀ f ∈ fs, ∀ i ∉ B, f i = 0)
    (t : Finset ι) (v g : State ι) :
    chain fs (crossPatch B t v g) = crossPatch B t v (chain fs g) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [chain,LinearMap.comp_apply,ih (fun h hh => hf h (List.mem_cons_of_mem _ hh)),
      crossPatch_mode_in (hf f (by simp))]
    rfl

def afterPatch (B : Finset ι) (fs : List (ι → ℂ)) (v g : State ι) :=
  ∑ t, ‖chain fs (crossPatch B t v g)‖^2

theorem clipped_patch (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ J, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (B : Finset ι) (v : State ι) :
    |afterPatch B fs v g - afterPatch B (clipRows J fs) v g| ≤ clipPrice M * d * ‖v‖^2 := by
  rw [afterPatch,afterPatch,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht := sum_le_sum (s := univ) fun t _ => chain_square hm hd ha hl hb (crossPatch B t v g)
  rwa [← mul_sum,crossPatch_norm,hg,one_pow,mul_one] at ht

theorem crossPatch_external (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (v : State ι) :
    |afterPatch B fs v g - ‖chain fs v‖^2| ≤ 2*clipPrice M * d * ‖v‖^2 := by
  have ht := clipped_patch hm hd ha hl hb hg B v
  have he : afterPatch B (clipRows B fs) v g = ‖chain (clipRows B fs) v‖^2 := by
    unfold afterPatch
    simp only [crossPatch_word_out (clip_zero (fs := fs) (B := B)),crossPatch_norm,hg,one_pow,mul_one]
  rw [he] at ht
  rw [abs_le] at ht ⊢
  have hh := abs_le.mp (chain_square hm hd ha hl hb v)
  constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2]

theorem crossPatch_internal (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ Bᶜ, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (hz : chain fs g = 0) (v : State ι) :
    afterPatch B fs v g - ‖chain fs v‖^2 ≤ 2*clipPrice M * d * ‖v‖^2 := by
  have ht := (abs_le.mp (clipped_patch hm hd ha hl hb hg B v)).2
  have he : afterPatch B (clipRows Bᶜ fs) v g = ‖v‖^2 * ‖chain (clipRows Bᶜ fs) g‖^2 := by
    have hi : ∀ f ∈ clipRows Bᶜ fs, ∀ i ∉ B, f i = 0 :=
      fun f hf i h => clip_zero f hf i (mem_compl.mpr h)
    simp only [afterPatch,crossPatch_word_in hi,crossPatch_norm]
  rw [he] at ht
  have hh := (abs_le.mp (chain_square hm hd ha hl hb g)).1
  rw [hz,norm_zero,zero_pow (by decide),hg,one_pow,mul_one] at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖),sq_nonneg ‖chain fs v‖]

end FCI.Bose.Pour
