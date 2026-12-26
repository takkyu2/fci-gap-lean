module

public import FCI.ClipWord

/-!
# Success branch of the test

Localise an observable to either side of the exchanged set. Outside, its
conditional expectation changes by at most the row tails. Inside only the
upper bound is needed and the reservoir is annihilated by the observable.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M d : ℝ}
    {B J : Finset ι} {fs : List (ι → ℂ)} {g : State ι}

def afterSwap (B : Finset ι) (fs : List (ι → ℂ)) (v g : State ι) :=
  ∑ t, ‖word fs (swap B 0 t v g)‖^2

theorem clipped_swap (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ J, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (B : Finset ι) (v : State ι) :
    |afterSwap B fs v g - afterSwap B (clipRows J fs) v g| ≤ clipPrice M * d * ‖v‖^2 := by
  rw [afterSwap,afterSwap,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht := sum_le_sum (s := univ) fun t _ => clipped_square hm hd ha hl hb (swap B 0 t v g)
  rwa [← mul_sum,swap_norm,hg,one_pow,mul_one] at ht

theorem swap_external (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ B, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (v : State ι) :
    |afterSwap B fs v g - ‖word fs v‖^2| ≤ 2*clipPrice M * d * ‖v‖^2 := by
  have ht := clipped_swap hm hd ha hl hb hg B v
  have he : afterSwap B (clipRows B fs) v g = ‖word (clipRows B fs) v‖^2 := by
    unfold afterSwap
    simp only [swap_word_out (clip_zero (fs := fs) (B := B)),swap_norm,hg,one_pow,mul_one]
  rw [he] at ht
  rw [abs_le] at ht ⊢
  have hh := abs_le.mp (clipped_square hm hd ha hl hb v)
  constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2]

theorem swap_internal (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hl : fs.length ≤ 4) (hb : ∀ f ∈ fs, ∑ i ∈ Bᶜ, ‖f i‖ ≤ d)
    (hg : ‖g‖ = 1) (hz : word fs g = 0) (v : State ι) :
    afterSwap B fs v g - ‖word fs v‖^2 ≤ 2*clipPrice M * d * ‖v‖^2 := by
  have ht := (abs_le.mp (clipped_swap hm hd ha hl hb hg B v)).2
  have he : afterSwap B (clipRows Bᶜ fs) v g = ‖v‖^2 * ‖word (clipRows Bᶜ fs) g‖^2 := by
    have hi : ∀ f ∈ clipRows Bᶜ fs, ∀ i ∉ B, f i = 0 :=
      fun f hf i h => clip_zero f hf i (mem_compl.mpr h)
    simp only [afterSwap,swap_word_in hi,swap_norm]
  rw [he] at ht
  have hh := (abs_le.mp (clipped_square hm hd ha hl hb g)).1
  rw [hz,norm_zero,zero_pow (by decide),hg,one_pow,mul_one] at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖),sq_nonneg ‖word fs v‖]

end FCI.Fock
