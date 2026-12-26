module

public import FCI.Bose.Spin.LocalDriver

/-!
# Control of the full compressed curvature in the doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

structure Current (F : Field L H) (W : Cell L H → Field L H) (d : Twist)
    (R M : ℝ) (Y : Terms L H) : Prop extends Localized (R/16) M Y where
  sum : ∀ t, Along F d t (total W Y t)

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
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry

theorem Phase.uniform (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Current F W dx R M Y₁) (hb : Current F W dy R M Y₂) :
    ∃ z : ℂ, ∀ t ∈ Berry.cell, ∀ X Y, Along Q dx t X → Along Q dy t Y →
      ‖Q t*Resolution.bracket X Y*Q t - z • Q t‖ ≤ 600*M^8*ε := by
  obtain ⟨C,hc,hC⟩ := p.approximation w h (.inl rfl) ha
  obtain ⟨D,hd,hD⟩ := p.approximation w h (.inr rfl) hb
  refine ⟨-tr2 (Q 0*Resolution.bracket (total W C 0) (total W D 0)),fun t ht X Y hx hy => ?_⟩
  have ha' := hC t X hx
  have hb' := hD t Y hy
  erw [neg_smul (tr2 (Q 0*Resolution.bracket (total W C 0) (total W D 0))) (Q t),sub_neg_eq_add]
  refine (curvature_norm (p.idem t) (p.proj t) X Y (total W C t) (total W D t)
    (tr2 (Q t * total W C t)) _).trans (le_trans ?_ (curvature_scale h.one p.positive.le))
  have hm := zero_le_one.trans h.one
  have he := p.positive
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left ha'.error (by norm_num))
      hb'.norm (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (bracket_size ha' (p.proj t)) (by norm_num))
      hb'.error (norm_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul_of_nonneg_left (total_center p w h hc t) (by norm_num))
      hb'.localNorm (norm_nonneg _) (by positivity))) (total_scalar p w h hc hd ht)
end

end Response

end FCI.Bose.Spin
