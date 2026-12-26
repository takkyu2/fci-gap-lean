module

public import FCI.Bose.Cert.Form
public import FCI.Cert.Sound

/-!
# Integer Gram factors on the plane fixed by the two collision identities
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

def admissible (d : ℕ) (x : ℕ → ℝ) : Prop :=
  (∑ h ∈ range (dim d), (slope d h:ℝ) * x h) = 0 ∧ (d%2 = 1 → x 0 = 0)

def nonnegative (d : ℕ) : Prop :=
  ∀ x, admissible d x → 0 ≤ form (dim d) (four rows d) x

lemma lin_eval (n : ℕ) (f : ℕ → ℤ) (x : ℕ → ℝ) :
    lin n ((List.range n).map f) x = ∑ h ∈ range n, (f h:ℝ) * x h := by
  apply sum_congr rfl
  intro i hi
  have h : i < n := mem_range.mp hi
  simp [entry,List.getD,h]

theorem nulls_zero {d : ℕ} {x : ℕ → ℝ} (hx : admissible d x) :
    form (dim d) (gram (nulls d)) x = 0 := by
  have hv : lin (dim d) ((List.range (dim d)).map (parityRow d)) x = 0 := by
    rw [lin_eval]
    have h : 0 ∈ range (dim d) := mem_range.mpr (Nat.zero_lt_succ _)
    rw [sum_eq_single_of_mem 0 h]
    · by_cases hd : d%2 = 1
      · rw [hx.2 hd,mul_zero]
      have h0 : d%2 = 0 := by omega
      simp [parityRow,h0]
    · intro i _ hi
      simp [parityRow,hi]
  rw [nulls,gram_cons,gram_cons,lin_eval,hx.1,hv]
  simp [form,gram,total]

theorem sound {d c : Nat} {G : List (List Int)} (h : checked d c G = true) :
    nonnegative d := by
  intro x hx
  have hr := diag_sound h x
  have hg := gram_nonneg (dim d) G x
  have he : form (dim d) (rest (four rows d) ⟨c,nulls d,G⟩) x =
      form (dim d) (four rows d) x + (c:ℝ) * form (dim d) (gram (nulls d)) x -
      form (dim d) (gram G) x := by
    simp only [form, rest, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_sum, mul_assoc]
  rw [he,nulls_zero hx,mul_zero,add_zero] at hr
  exact hg.trans (sub_nonneg.mp hr)

end FCI.EvenCert
