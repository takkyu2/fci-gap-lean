module

public import FCI.FluxApprox
public import FCI.BracketCompression

/-!
# The two projector derivatives admit local representations at uniform precision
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

structure Current (F : Field L H) (W : Cell L H → Field L H) (d : Twist)
    (R M : ℝ) (Y : Terms L H) : Prop extends Localized (R/16) M Y where
  sum : ∀ t, Along F d t (total W Y t)

structure Approximation (Q : EndC L H) (M ε : ℝ) (X B : EndC L H) : Prop where
  norm : ‖X‖ ≤ M^3
  localNorm : ‖B‖ ≤ 2*M^3
  error : ‖X-bracket B Q‖ ≤ 7*M^5*ε

omit [NeZero L] [NeZero H] in
theorem Along.unique {A B : EndC L H} (h : Along Q d t A) (h' : Along Q d t B) :
    A = B := HasDerivAt.unique h h'

omit [NeZero L] [NeZero H] in
theorem approx_variation (hg : Gap V K c η δ) (hv : Variation K V.starProjection A X)
    (hm : 1 ≤ M) (hd : 4/δ ≤ M) (he : (1:ℝ)/4^n ≤ ε) (ha : ‖A‖ ≤ M*M)
    (hb : ‖B‖ ≤ M*(2*M^2)) (hh : ‖driver K δ A n-B‖ ≤ 3*M^5*ε) :
    Approximation V.starProjection M ε X B := by
  have hm' := zero_le_one.trans hm
  have hε := le_trans (by positivity) he
  have hi : 4/δ * ‖A‖ ≤ M^3 :=
    (mul_le_mul hd ha (norm_nonneg _) hm').trans_eq (by ring)
  refine ⟨le_trans ?_ hi, hb.trans_eq (by ring),?_⟩
  · have hh' := (hg.variation hv).trans (mul_le_mul_of_nonneg_left (leak_norm ..) (by norm_num))
    rw [div_mul_eq_mul_div,le_div_iff₀ hg.positive,mul_comm]
    exact hh'
  have hy : 4/δ * (‖A‖/4^n) ≤ M^3*ε := by
    rw [← mul_div_assoc,div_eq_mul_one_div]
    exact mul_le_mul hi he (by positivity) (by positivity)
  have hz : ‖bracket (driver K δ A n) V.starProjection - bracket B V.starProjection‖ ≤
      2*(3*M^5*ε) := by
    rw [← bracket_sub]
    exact (bracket_norm ..).trans ((mul_le_of_le_one_right (by positivity) (proj_norm V)).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((hg.driver_error hv n).trans hy) hz).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide : 3 ≤ 5)) hε]

theorem Phase.approximation (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (hd : Axis d) (hy : Current F W d R M Y₁) :
    ∃ Z, Localized R (2*M^2) Z ∧ ∀ t X, Along Q d t X →
      Approximation (Q t) M ε X (total W Z t) := by
  obtain ⟨Z,hz,he⟩ := p.local_driver w h hy.toLocalized
  refine ⟨Z,hz,fun t X hx => ?_⟩
  obtain ⟨A',X',ha,hx',hv⟩ := p.slope t d hd
  obtain ⟨V,c,η,hq,_,hg⟩ := p.band t
  rw [ha.unique (hy.sum t),hx'.unique hx,hq] at hv
  rw [hq]
  have hl : Localized R M Y₁ :=
    ⟨fun x => (hy.disk x).enlarge (by linarith [p.radius]),hy.norm⟩
  exact approx_variation hg hv h.one h.scale p.err (hl.total_norm w h t)
    (hz.total_norm w h t) (he t)

end Flux
end FCI.Box
