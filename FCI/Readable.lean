module

public import FCI.DressedForms

/-!
# Uniform choice of the two exponents at bounded aspect ratio
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen Flow

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {P K ρ b w : ℝ}

theorem Blind.reduce (h : Blind V m ε) (hz : z ≤ m) (he : ε ≤ η) : Blind V z η := by
  intro x A ha hs u hu
  exact (h x A (ha.mono (sites_mono (inside_mono hz x))) hs u hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (sq_nonneg _))

omit [NeZero L] [NeZero H] in
theorem aspect_sizes (hk : 1 ≤ K) (hw : 0 ≤ w) (h : (max L H : ℕ) ≤ K*w^2) :
    √(2*(L+(H:ℝ))) ≤ 2*K*w ∧ L*(H:ℝ) ≤ K^2*w^4 := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hl := (Nat.cast_le (α := ℝ) |>.mpr (le_max_left L H)).trans h
  have hh := (Nat.cast_le (α := ℝ) |>.mpr (le_max_right L H)).trans h
  constructor
  · refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hi := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) (sq_nonneg w)
    linarith only [hi,hl,hh]
  · exact (mul_le_mul hl hh (by positivity) (by positivity)).trans_eq (by ring)

theorem large_scale (C : ℝ) : ∃ m₁ : ℕ, ∀ m ≥ m₁, C ≤ √(m:ℝ) := by
  obtain ⟨m₁,hm⟩ := exists_nat_ge (C^2)
  exact ⟨m₁,fun m h => le_sqrt_of_sq_le (hm.trans (Nat.cast_le.mpr h))⟩

theorem uniform_readable (hk : 1 ≤ K) (hv : 0 < ν) :
    ∃ a > 0, ∃ b > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
      ∀ t : Twist, Readable (ground L H t N) ν a (attenuation b (√(min L H:ℕ))) := by
  obtain ⟨ρ,hρ,P,hp,m₁,h⟩ := uniform_blind K
  have hh : 0 < K := zero_lt_one.trans_le hk
  let b := min P (ν*√ρ/2)
  let a := min ν (b/(2*K))
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨m₂,h₂⟩ := large_scale (max 1 (2/√ρ))
  refine ⟨a,ha,b,hb,max m₁ m₂,?_⟩
  intro L H N hL hH hm hc he t
  let w := √(min L H:ℕ)
  have hw : w^2 = (min L H:ℕ) := sq_sqrt (by positivity)
  have hw' : 0 ≤ w := sqrt_nonneg _
  have ht := h₂ _ (le_of_max_le_right hm)
  have hl : 1 ≤ w := le_of_max_le_left ht
  have hz : 2 ≤ √ρ*w := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_of_max_le_right ht)
  refine ⟨ground_three he t,ha,min_le_left ..,?_,√ρ*w,by linarith,?_,?_⟩
  · have hi := (aspect_sizes (L := L) (H := H) hk hw' (by rwa [hw])).1
    have hd := mul_le_mul_of_nonneg_left hi ha.le
    have hu := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
      (show a ≤ b/(2*K) from min_le_right ..)
    change attenuation b w ≤ _
    apply exp_le_exp.mpr
    linarith only [hd,mul_le_mul_of_nonneg_right hu hw']
  · change _ ≤ attenuation b w
    apply exp_le_exp.mpr
    have hu : b ≤ ν*√ρ/2 := min_le_right ..
    linarith only [mul_le_mul_of_nonneg_left hz hv.le,mul_le_mul_of_nonneg_right hu hw']
  · apply (h L H N (le_of_max_le_left hm) hc he t).reduce
    · rw [mul_pow,sq_sqrt hρ.le,hw]
    change exp _ ≤ attenuation b w
    rw [← hw]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (show w ≤ w^2 by nlinarith) hp.le,
      mul_le_mul_of_nonneg_right (show b ≤ P from min_le_left ..) hw']

end FCI.Box
