module

public import FCI.Bose.Pour.Sample

/-!
# Hard-core exclusion pays the full sampling bill out of the upper band
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]

theorem single_error (t : Twist) (x : Cell L H) (s : Site) (v : Space L H) :
    ‖Bose.lower (pick x s) (wave t x (Z s) v)‖ ≤ mag (Z s) * ‖leak t (pick x s) v‖ := by
  obtain ⟨a,ha,he⟩ := wave_sample t x s
  rw [he,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,Bose.lower_sq,
    zero_sub,norm_smul,norm_neg,← ha]
  exact mul_le_mul_of_nonneg_left (lower_contract ..) (norm_nonneg _)

theorem double_error (t : Twist) (x : Cell L H) (s : Site) (v : Space L H)
    {C : ℝ} (hc : ∀ u, ‖wave t x (Z s) u‖ ≤ C*‖u‖) :
    ‖field t v x (Z s)‖ ≤ mag (Z s) * (mag (Z s) + C) * ‖leak t (pick x s) v‖ := by
  obtain ⟨a,ha,he⟩ := wave_sample t x s
  change ‖wave t x (Z s) (wave t x (Z s) v)‖ ≤ _
  have hw : wave t x (Z s) (Bose.lower (pick x s) v) =
      Bose.lower (pick x s) (wave t x (Z s) v) := row_lower ..
  conv_lhs => arg 1; arg 2; rw [he,LinearMap.smul_apply,LinearMap.sub_apply]
  rw [map_smul,map_sub,hw,norm_smul,mul_assoc,add_mul,← ha]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add ?_ (hc _))) (norm_nonneg _)
  rw [ha]
  exact single_error ..

theorem first_error (t : Twist) (x : Cell L H) (s : Site) (v : Space L H)
    {C : ℝ} (hc : ∀ u, ‖speed t x (Z s) u‖ ≤ C*‖u‖) (hn : 0 ≤ C) :
    ‖Bose.lower (pick x s) (deriv (field t v x) (Z s))‖ ≤
      2*C*mag (Z s)*‖leak t (pick x s) v‖ := by
  have hw (u) : Bose.lower (pick x s) (speed t x (Z s) u) =
      speed t x (Z s) (Bose.lower (pick x s) u) := (row_lower ..).symm
  rw [(field_deriv ..).deriv,map_smul,hw,norm_smul,Complex.norm_ofNat,
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hc _).trans
    (mul_le_mul_of_nonneg_left (single_error ..) hn)) (by norm_num)

theorem debit (s : Site) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (v : Space L H),
      (∑ x, cost (pick x s) (field t v x) (Z s)) ≤ C * Canonical.spinHigh t v := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hC,hz⟩ := beam_root h ‖Z s‖
  obtain ⟨E,hE,he⟩ := speed_root h (Z s)
  have hr := half_pos h.pos
  let K := (mag (Z s)*(mag (Z s)+rowSum (r/2) C))^2 +
    (2*rowSum (r/2) E*mag (Z s))^2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun {L H} _ _ t v => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pick_sum s t v) hK)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw (u) : ‖wave t x (Z s) u‖ ≤ rowSum (r/2) C * ‖u‖ :=
    (row_bound ..).trans (mul_le_mul_of_nonneg_right
      ((hz t x _ le_rfl).sum hr hC) (norm_nonneg _))
  have hs (u) : ‖speed t x (Z s) u‖ ≤ rowSum (r/2) E * ‖u‖ :=
    (row_bound ..).trans (mul_le_mul_of_nonneg_right ((he t x).sum hr hE) (norm_nonneg _))
  unfold K cost
  rw [add_mul,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (double_error t x s v hw) _)
    (pow_le_pow_left₀ (norm_nonneg _) (first_error t x s v hs (rowSum_nn hE)) _)

end FCI.Bose.Pour
