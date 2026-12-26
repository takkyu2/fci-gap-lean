module

public import FCI.Bose.Spin.Erase

/-!
# Uniform scales at which a spin measurement sees only the mean
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {P K ρ b w : ℝ}

theorem Blind.reduce (h : Blind V m ε) (hz : z ≤ m) (he : ε ≤ η) : Blind V z η := by
  intro x A ha hs u hu
  exact (h x A (ha.mono (sites_mono (inside_mono hz x))) hs u hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (sq_nonneg _))
end

section
variable {K ν : ℝ}
theorem uniform_readable (hk : 1 ≤ K) (hv : 0 < ν) :
    ∃ a > 0, ∃ b > 0, ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 2*N →
      ∀ t : Twist, Readable (Bose.ground L H t N) ν a (attenuation b (√(min L H:ℕ))) := by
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
  refine ⟨Bose.ground_two he t,ha,min_le_left ..,?_,√ρ*w,by linarith,?_,?_⟩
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
end

end FCI.Bose.Spin
