module

public import FCI.CenterSum
public import FCI.TraceBand

/-!
# Uniform absorption of the volume and the long-range hopping tail
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

theorem split_scale (hr' : 0 < r) (hρ : 0 < ρ) (ha : 0 < a) (hd : 0 < δ)
    (hm : 0 ≤ M) (K : ℝ) : ∃ b > 0, ∃ m₀ : ℕ,
    ∀ (L H : ℕ), m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
      let u : ℝ := (min L H : ℕ)
      exp (-b*u) ≤ δ/2/128 ∧ 4*exp (-a*u) ≤ exp (-b*u) ∧
      L*(H:ℝ)*((2*(2*exp (-a*u))+2*exp (-(4*r)*(ρ*u)))*M) ≤ exp (-b*u) := by
  let v := min a (4*r*ρ)
  have hv : 0 < v := lt_min ha (by positivity)
  let b := v/2
  have hb : 0 < b := half_pos hv
  have ht : ∀ᶠ u : ℝ in atTop, exp (-b*u) ≤ δ/2/128 :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hb))).eventually (ge_mem_nhds (by positivity))
  have h₁ := Mesh.poly_drop (K^2*6*M) 2 (show b < v from half_lt_self hv)
  have h₂ := Mesh.poly_drop 4 0 ((show b < v from half_lt_self hv).trans_le (min_le_left ..))
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (ht.and (h₁.and h₂)))
  refine ⟨b,hb,m₀,fun L H hl hk => ?_⟩
  let u : ℝ := (min L H : ℕ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  obtain ⟨h₃,h₄,h₅⟩ := h₀ _ hl
  rw [pow_zero,mul_one] at h₅
  have hi : L*(H:ℝ) ≤ K^2*u^2 := by
    have he := (Nat.cast_le (α := ℝ) |>.mpr (le_max_left L H)).trans hk
    have hf := (Nat.cast_le (α := ℝ) |>.mpr (le_max_right L H)).trans hk
    rw [← mul_pow,sq]
    exact mul_le_mul he hf (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans he)
  have hj : exp (-a*u) ≤ exp (-v*u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hu)
  have hh : exp (-(4*r)*(ρ*u)) ≤ exp (-v*u) := by
    rw [← mul_assoc,neg_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) hu)
  refine ⟨h₃,h₅,le_trans ?_ h₄⟩
  have he : 2*(2*exp (-a*u))+2*exp (-(4*r)*(ρ*u)) ≤ 6*exp (-v*u) := by linarith only [hj,hh]
  exact (mul_le_mul hi (mul_le_mul_of_nonneg_right he hm) (by positivity)
    (by positivity)).trans_eq (by unfold u; ring)

end FCI.Box
