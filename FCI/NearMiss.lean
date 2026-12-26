module

public import FCI.Graded

/-!
# Detection-weighted error on the branch with no exchange
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M d c : ℝ} {fs ds : List (ι → ℂ)} {f : ι → ℂ}

def wordPrice (M : ℝ) (k : ℕ) := (k:ℝ)*M^k

theorem price_nn (k : ℕ) (hm : 0 ≤ M) : 0 ≤ wordPrice M k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm _)

theorem price_bound (hm : 1 ≤ M) {k : ℕ} (hk : k ≤ 4) :
    wordPrice M k ≤ wordPrice M 4 :=
  mul_le_mul (by exact_mod_cast hk : (k:ℝ) ≤ (↑(4:ℕ):ℝ)) (pow_le_pow_right₀ hm hk)
    (pow_nonneg (zero_le_one.trans hm) _) (Nat.cast_nonneg _)

theorem price_succ (hm : 1 ≤ M) (k : ℕ) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    M * (wordPrice M k * a * x) + a * (M^k * x) ≤ wordPrice M (k+1)*a*x := by
  have h := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hm) k) ha) hx)
  simp only [wordPrice,Nat.cast_add,Nat.cast_one,pow_succ]
  linarith only [h]

theorem miss_single (hm : 1 ≤ M) (hd : 0 ≤ d) (h : boundedRows M ds)
    (hc : 0 ≤ c) (hu : ∀ g ∈ ds, ‖overlap f g‖ ≤ d) (v : State ι) :
    ‖mode f (miss (word ds) c v) - miss (word ds) c (mode f v)‖ ≤
      (c * wordPrice M ds.length * d) * ‖word ds v‖ := by
  rw [miss_error,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (graded_bound hm hd h hu _) hc).trans_eq (by
    unfold wordPrice; ring)

theorem miss_word (hm : 1 ≤ M) (hd : 0 ≤ d) (h : boundedRows M ds)
    (hc : 0 ≤ c) (ha : boundedRows M fs)
    (hu : ∀ f ∈ fs, ∀ g ∈ ds, ‖overlap f g‖ ≤ d) (v : State ι) :
    ‖word fs (miss (word ds) c v) - miss (word ds) c (word fs v)‖ ≤
      wordPrice M fs.length * (c * wordPrice M ds.length * d) * ‖word ds v‖ := by
  have hp := zero_le_one.trans hm
  induction fs with
  | nil => simp [word,wordPrice]
  | cons f fs ih =>
    let K := c * wordPrice M ds.length * d
    have hk : 0 ≤ K := mul_nonneg (mul_nonneg hc (price_nn _ hp)) hd
    let u := word fs v
    let L := miss (word ds) c
    have h₁ := ih ha.tail (fun w hw => hu w (List.mem_cons_of_mem _ hw))
    have h₂ := miss_single hm hd h hc (hu f (by simp)) u
    have he : ‖word ds u‖ ≤ M^fs.length * ‖word ds v‖ := by
      unfold u
      rw [norm_words]
      exact ha.tail.norm hp _
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (mode f (L u)) _).trans
    rw [← map_sub]
    have h₃ := (l1_mode ha.head _).trans (mul_le_mul_of_nonneg_left h₁ hp)
    apply (add_le_add h₃ (h₂.trans (mul_le_mul_of_nonneg_left he hk))).trans
    rw [List.length_cons]
    exact price_succ hm _ _ _ hk (norm_nonneg _)

end FCI.Fock
