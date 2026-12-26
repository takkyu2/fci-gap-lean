module

public import FCI.Bose.Canonical.ImageMass

/-!
# Unit bound for the periodized local Gaussian
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Radial
open _root_.FCI.Frame
variable {b : ℝ} {L H m : ℕ} [NeZero L] [NeZero H]

theorem finite_gaussian (hb : 0 < b) (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (s : Finset Site) :
    ∑ j ∈ s, bell b (x+wind L H j) ≤ 1 + residue b m := by
  rcases s.eq_empty_or_nonempty with h | h
  · simpa [h] using add_nonneg zero_le_one (residue_nonneg b m)
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun j => ‖x+wind L H j‖) h
  rw [← add_sum_erase s _ hk]
  refine add_le_add (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
    (sq_nonneg _))) ?_
  let f := fun j => turn (2*L) H (j-k)
  have hf : Function.Injective f := (turn_inj (2*L) H).comp (show Function.Injective (fun j => j-k) from sub_left_injective)
  have he := (gaussian_sum (show 0 < b/16 by positivity)).sum_le_tsum
    ((s.erase k).image f) (fun _ _ => (exp_pos _).le)
  rw [sum_image hf.injOn] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos (-(b/16)*(m:ℝ)^2)).le)
  rw [mul_sum]
  exact sum_le_sum fun j hj => image_small hb hl hh x j k (mem_erase.mp hj).1
    (hmin _ (mem_erase.mp hj).2)

def wrapped (L H : ℕ) (b : ℝ) (x : ℂ) := ∑' j, bell b (x + wind L H j)

theorem wrapped_sum (hb : 0 < b) (L H : ℕ) [NeZero L] [NeZero H] (x : ℂ) :
    HasSum (fun j => bell b (x+wind L H j)) (wrapped L H b x) :=
  (summable_of_sum_le (fun _ => (bell_pos ..).le)
    (finite_gaussian hb (Nat.zero_le L) (Nat.zero_le H) x)).hasSum

theorem wrapped_bound (hb : 0 < b) (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) :
    wrapped L H b x ≤ 1 + residue b m :=
  (wrapped_sum hb L H x).summable.tsum_le_of_sum_le (finite_gaussian hb hl hh x)

theorem wrapped_le :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ x, 99/100 * wrapped L H (1/8192) x ≤ 1 := by
  have hb : (0:ℝ) < 1/8192 := by norm_num
  obtain ⟨m₀,he⟩ := eventually_atTop.mp ((residue_vanish hb).eventually_lt_const
    (show (0:ℝ) < 1/100 by norm_num))
  exact ⟨m₀, fun L H _ _ hl hh x => by linarith only [wrapped_bound hb hl hh x,he m₀ le_rfl]⟩

end FCI.Bose.Canonical
