module

public import FCI.Bose.Cap.Cut

/-!
# Localizing the scalar loss on the endpoints of a single lowering word
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
def touches (i : ι) (p : Word ι) : ℝ := if i ∈ legs p then 1 else 0

omit [Fintype ι] in
theorem touches_nn (i : ι) (p : Word ι) : 0 ≤ touches i p := by
  unfold touches; split <;> norm_num

theorem slot_sum (p : Word ι) (a : ℝ) (i : ι) (v : Ket ι K) :
    (∑ s, slot a i v (s+jump K p)) = ledger a i v :=
  Fintype.sum_equiv (Equiv.addRight (jump K p)) _ _ (fun _ => rfl)

theorem value_le (hc : 1 ≤ c) (hv : Limited c v) (s : Config ι K) (p : Word ι) :
    ‖lowerWord K p v s‖ ≤ c * ‖v (s+jump K p)‖ := by
  rw [lower_at,norm_mul]
  by_cases hh : v (s+jump K p) = 0
  · rw [hh,norm_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (amplitude_le hc (hv _ hh)) (norm_nonneg _)

theorem Limited.word (hv : Limited c v) (p : Word ι) : Limited c (lowerWord K p v) := by
  intro s hs i
  rw [lower_at,mul_ne_zero_iff] at hs
  exact (affects hs.1 i).1.trans (hv _ hs.2 i)

theorem word_bound (hc : 1 ≤ c) (hv : Limited c v) (p : Word ι) :
    ‖lowerWord K p v‖ ≤ c * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine (sum_le_sum (s:=univ) fun s _ => pow_le_pow_left₀ (norm_nonneg _)
    (value_le hc hv s p) 2).trans_eq ?_
  exact Fintype.sum_equiv (Equiv.addRight (jump K p)) _ _ fun s => mul_pow _ _ _

def delta (a : ℝ) (far : Bool) (i : ι) (s : Config ι K) (p q : Word ι) :=
  jumpDiff a far (s i).val ((s+jump K p) i).val ((s+jump K q) i).val

omit [Fintype ι] in
theorem delta_one (h : Cut a c) (far : Bool) (i : ι)
    (hp : amplitude s p ≠ 0) (hq : amplitude s q ≠ 0) :
    (c:ℝ)^2 * |delta a far i s p q| ≤
      (touches i p+touches i q)* (tax a*radiusLoss c far) * budget a ((s+jump K p) i).val := by
  obtain ⟨h₁,h₂,h₃⟩ := affects hp i
  obtain ⟨k₁,k₂,k₃⟩ := affects hq i
  have hn := touches_nn i p
  have hm := touches_nn i q
  have hg := budget_nn a ((s+jump K p) i).val
  have hr := radiusLoss_nn c far
  have ht := tax_nn a
  by_cases he : i ∈ legs p ∨ i ∈ legs q
  · have h' : 1 ≤ touches i p + touches i q := by
      rcases he with he|he
      · rw [touches,ite_eq_left he]; linarith
      · have hh : touches i q = 1 := by rw [touches,ite_eq_left he]
        linarith
    refine (jumpDiff_bound h far h₁ k₁ h₂ k₂).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h') hg
  push Not at he
  rw [delta,h₃ he.1,k₃ he.2,jumpDiff_same,abs_zero,mul_zero]
  exact mul_nonneg (by positivity) (budget_nn ..)

end FCI.Bose.Cap
