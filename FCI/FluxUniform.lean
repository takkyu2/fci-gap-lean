module

public import FCI.FluxSlope

/-!
# The complete curvature operator is exponentially close to a single scalar
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

theorem curvature_scale (hm : 1 ≤ M) (he : 0 ≤ ε) :
    (2*(7*M^5*ε)*M^3 + 2*(4*M^3)*(7*M^5*ε)) + 2*(M*(ε*(2*M^2)))*(2*M^3) +
      M*(M*((1+16*π*M^2)*(2*(2*M^2)*(2*M^2))*ε)) ≤ 600*M^8*ε := by
  have hπ := mul_le_mul_of_nonneg_right (show π ≤ 4 from pi_lt_four.le)
    (show 0 ≤ M^8*ε by positivity)
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide : 6 ≤ 8)) he
  linarith only [hπ,hp,show 0 ≤ M^8*ε by positivity]

omit [NeZero L] [NeZero H] in
theorem bracket_size (h : Approximation P M ε X A) (hp : ‖P‖ ≤ 1) :
    ‖bracket A P‖ ≤ 4*M^3 :=
  (bracket_norm ..).trans ((mul_le_of_le_one_right (by positivity) hp).trans
    ((mul_le_mul_of_nonneg_left h.localNorm (by norm_num)).trans_eq (by ring)))

open Berry

theorem Phase.uniform (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Current F W dx R M Y₁) (hb : Current F W dy R M Y₂) :
    ∃ z : ℂ, ∀ t ∈ Berry.cell, ∀ X Y, Along Q dx t X → Along Q dy t Y →
      ‖Q t*bracket X Y*Q t - z • Q t‖ ≤ 600*M^8*ε := by
  obtain ⟨C,hc,hC⟩ := p.approximation w h (.inl rfl) ha
  obtain ⟨D,hd,hD⟩ := p.approximation w h (.inr rfl) hb
  refine ⟨-tr3 (Q 0*bracket (total W C 0) (total W D 0)),fun t ht X Y hx hy => ?_⟩
  have ha' := hC t X hx
  have hb' := hD t Y hy
  erw [neg_smul (tr3 (Q 0*bracket (total W C 0) (total W D 0))) (Q t),sub_neg_eq_add]
  refine (curvature_norm (p.idem t) (p.proj t) X Y (total W C t) (total W D t)
    (tr3 (Q t * total W C t)) _).trans (le_trans ?_ (curvature_scale h.one p.positive.le))
  have hm := zero_le_one.trans h.one
  have he := p.positive
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left ha'.error (by norm_num))
      hb'.norm (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (bracket_size ha' (p.proj t)) (by norm_num))
      hb'.error (norm_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul_of_nonneg_left (total_center p w h hc t) (by norm_num))
      hb'.localNorm (norm_nonneg _) (by positivity))) (total_scalar p w h hc hd ht)

end Flux
end FCI.Box
