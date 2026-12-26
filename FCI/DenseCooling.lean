module

public import FCI.DenseGeometry

/-!
# Uniform cooling data and a blind disk in the enlarged host
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}

structure Bath (R : Resources) (W J : ℕ) (τ : ℝ) (p : Pulse (Space D D)) [NeZero D] : Prop where
  cooled : Cooled p 0 J R.μ R.c R.C
  data : SignalData R.P p 0 J R.P.ν W
  small : attenuation R.P.ν (√(2*(D+(D:ℝ))))*12 ≤ 48*τ

theorem uniform_bath (R : Resources) (ht : 0 < τ) :
    ∃ m : ℕ, ∀ {W D J : ℕ} [NeZero D], m ≤ W → W^2 ≤ D → D*D = 3*J →
    ∃ p : Pulse (Space D D), Bath R W J τ p := by
  obtain ⟨ρ,hr,e,he,m₁,h₁⟩ := uniform_blind 1
  obtain ⟨m₂,h₂⟩ := exists_nat_ge (max (1/ρ) (max (4/e^2) (τ⁻¹/R.P.ν)))
  refine ⟨1+R.m₀+m₁+m₂,?_⟩
  intro W D J _ hw hd hm
  have hl : W ≤ D := le_trans (le_self_pow₀ (by omega : 1 ≤ W) (by decide : (2:ℕ) ≠ 0)) hd
  have h₃ := h₂.trans (Nat.cast_le.mpr (show m₂ ≤ W by omega))
  obtain ⟨hf,hg,hk⟩ := show 1/ρ ≤ W ∧ 4/e^2 ≤ W ∧ τ⁻¹/R.P.ν ≤ W by
    simpa only [max_le_iff] using h₃
  obtain ⟨p,hp,hc⟩ := R.cool D D J (by omega) (by omega) hm 0
  have hv : (W:ℝ)^2 ≤ D := by exact_mod_cast hd
  have hy : (W:ℝ) ≤ ρ*D := by
    have hu := (div_le_iff₀ hr).mp hf
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg W),
      mul_le_mul_of_nonneg_left hv hr.le]
  have hz : √(2*(D+(D:ℝ))) ≤ e*D := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hu := (div_le_iff₀ (by positivity : 0 < e^2)).mp (hg.trans (Nat.cast_le.mpr hl))
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg D)]
  have hu : exp (-e*D) ≤ attenuation R.P.ν (√(2*(D+(D:ℝ)))) := by
    have hv := R.P.time
    rw [attenuation,exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg ((mul_le_of_le_one_left (sqrt_nonneg _) (by linarith)).trans hz)
  refine ⟨p,hc,⟨hm,hp,⟨R.c,hc.relax⟩,?_,R.P.decay,R.P.time⟩,?_⟩
  · have hi := h₁ D D J (by omega) (by simp) hm 0
    rw [min_self] at hi
    intro x X hX hs v hv
    exact (hi x X (hX.mono (sites_mono (inside_mono hy x))) hs v hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (sq_nonneg _))
  · have hd' : (W:ℝ) ≤ √(2*(D+(D:ℝ))) := le_sqrt_of_sq_le (by linarith)
    have hx := (div_le_iff₀ R.P.decay).mp hk
    have hi := mul_le_mul_of_nonneg_left hd' R.P.decay.le
    have hn : τ⁻¹ ≤ exp (R.P.ν*√(2*(D+(D:ℝ)))) := by
      linarith only [hx,hi,add_one_le_exp (R.P.ν*√(2*(D+(D:ℝ))))]
    rw [attenuation,neg_mul,exp_neg]
    have hh := one_div_le_one_div_of_le (inv_pos.mpr ht) hn
    rw [one_div,one_div,inv_inv] at hh
    linarith

end FCI.Box.Dense
