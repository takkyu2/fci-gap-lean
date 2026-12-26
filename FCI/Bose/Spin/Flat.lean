module

public import FCI.Bose.Spin.Direction

/-!
# Flat local twists and the phase correction in the doublet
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

/-- Two nested lengths suffice. Currents start inside R/16. The constant
background vanishes on the larger disk after conjugating with W. -/
structure Flat (F : Field L H) (W : Cell L H → Field L H) (R M : ℝ) : Prop where
  unit : ∀ x t, W x t ∈ _root_.unitary (EndC L H)
  zero : ∀ x, W x 0 = 1
  keep : ∀ x t {y r A}, Disk y r A → Disk y r (phased W x A t)
  agree : ∀ {x y}, sep x y ≤ 2*R → ∀ {A}, Disk y R A → ∀ t,
    phased W y A t = phased W x A t
  remote : ∀ x t, Distant x R (F t - phased W x (F 0) t) ∧ ‖F t - phased W x (F 0) t‖ ≤ M
  slope : ∀ x t d, Axis d → ∃ G : EndC L H, star G = -G ∧
    (∀ B, Along (phased W x B) d t (Resolution.bracket G (phased W x B t))) ∧
    ∀ A, Along F d t A →
      Distant x (64*R) (A+adjointAction (F t) G) ∧ ‖A+adjointAction (F t) G‖ ≤ M

structure Phase (F Q : Field L H) (δ R ε : ℝ) (n : ℕ) : Prop where
  err : (1:ℝ)/4^n ≤ ε
  small : ε ≤ 1
  reach : ∀ t, Reach (F t) δ R ε n
  back : ∀ t, Reach (F t) δ (64*R) ε n
  band : ∀ t, ∃ (V : Submodule ℂ (Space L H)) (c η : ℝ), Q t = V.starProjection ∧
    finrank ℂ V = 2 ∧ Gap V (F t) c η δ
  slope : ∀ t d, Axis d → ∃ A X, Along F d t A ∧ Along Q d t X ∧ Variation (F t) (Q t) A X
  blind : ∀ t x A, Disk x (3*R) A →
    ‖Q t*A*Q t - tr2 (Q t*A) • Q t‖ ≤ ε*‖A‖

theorem Flat.norm (h : Flat F W R M) (x : Cell L H) (A : EndC L H) (t : Twist) :
    ‖phased W x A t‖ ≤ ‖A‖ := pull_norm (h.unit x t) _

theorem Phase.positive (h : Phase F Q δ R ε n) : 0 < ε := lt_of_lt_of_le (by positivity) h.err

theorem Phase.radius (h : Phase F Q δ R ε n) : 0 ≤ R := (h.reach 0).radius

theorem Phase.gap (h : Phase F Q δ R ε n) : 0 < δ := (h.reach 0).gap
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

theorem phase_slope (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (t d : Twist) (hd : Axis d) :
    ∃ z, Along (fun t => tr2 (Q t * phased W x A t)) d t z ∧
      ‖z‖ ≤ 4*M^2*‖A‖*ε := by
  obtain ⟨B,X,hb,hx,hv⟩ := p.slope t d hd
  obtain ⟨G,hg,hy,hf⟩ := w.slope x t d hd
  obtain ⟨hr,hm⟩ := hf B hb
  refine ⟨_,trace_along hx (hy A),?_⟩
  obtain ⟨V,c,η,he,ht,hgap⟩ := p.band t
  rw [he] at hv ⊢
  have hA := (w.keep x t ha).enlarge (show 3*R ≤ 64*R/16 by linarith [p.radius])
  have he' := background hgap ht hv hg hA hr (p.back t) p.err
  have hp := p.positive
  have hδ := p.gap
  have hτ := duration_pos p.gap
  have hM : 0 ≤ M := zero_le_one.trans h.one
  refine he'.trans ?_
  have hu := w.norm x A t
  rw [show 4*M^2 = 2*(M+M)*M by ring]
  gcongr
  · exact h.scale
  · exact h.time

theorem phase_trace (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (ht : t ∈ Berry.cell) :
    ‖tr2 (Q t * phased W x A t) - tr2 (Q 0*A)‖ ≤ 16*π*M^2*‖A‖*ε := by
  have hp := p.positive
  have hi := cell_bound (f := fun t => tr2 (Q t * phased W x A t))
    (M := 4*M^2*‖A‖*ε) (by positivity) (fun d hd t => phase_slope p w h ha t d hd) ht
  simp only [phased,w.zero,Flow.pull_one] at hi
  exact hi.trans_eq (by ring)
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

theorem Phase.proj (p : Phase F Q δ R ε n) (t : Twist) : ‖Q t‖ ≤ 1 := by
  obtain ⟨V,_,_,he,_⟩ := p.band t
  exact he.symm ▸ proj_norm V

theorem Phase.idem (p : Phase F Q δ R ε n) (t : Twist) : Q t * Q t = Q t := by
  obtain ⟨V,_,_,he,_⟩ := p.band t
  rw [he,projection_sq]

theorem scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x (3*R) A) (ht : t ∈ Berry.cell) :
    ‖Q t*phased W x A t*Q t - tr2 (Q 0*A) • Q t‖ ≤ (1+16*π*M^2)*‖A‖*ε := by
  let B := phased W x A t
  have hb := (p.blind t x _ (w.keep x t ha)).trans
    (mul_le_mul_of_nonneg_left (w.norm x A t) p.positive.le)
  have he := phase_trace p w h ha ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tr2 (Q t*B) • Q t) _).trans ?_
  erw [← sub_smul (tr2 (Q t*B)) (tr2 (Q 0*A)) (Q t),norm_smul]
  refine (add_le_add hb ((mul_le_of_le_one_right (norm_nonneg _) (p.proj t)).trans he)).trans_eq ?_
  ring

theorem bracket_local (w : Flat F W R M) (ha : Disk x R A) (hb : Disk y R B) :
    Disk x (3*R) (Resolution.bracket A B) ∧ ∀ t,
      Resolution.bracket (phased W x A t) (phased W y B t) = phased W x (Resolution.bracket A B) t := by
  by_cases he : sep x y ≤ 2*R
  · have hr : 0 ≤ R := by linarith [sep_nn x y]
    refine ⟨(ha.enlarge (by linarith : R ≤ 3*R)).bracket_mem (hb.shift (by linarith)),fun t => ?_⟩
    rw [w.agree he hb t,phased,phased,phased,pull_bracket (w.unit x t)]
  · have hh : R+R < sep y x := by rw [sep_symm]; linarith
    have hz : Resolution.bracket A B = 0 := sub_eq_zero.mpr (ha.far hh _ hb).eq
    rw [hz]
    refine ⟨Supported.zero _ _,fun t => ?_⟩
    rw [show phased W x 0 t = 0 from map_zero (Flow.pull (W x t))]
    exact sub_eq_zero.mpr ((w.keep x t ha).far hh _ (w.keep y t hb)).eq

theorem bracket_scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (ha : Disk x R A) (hb : Disk y R B) (ht : t ∈ Berry.cell) :
    ‖Q t*Resolution.bracket (phased W x A t) (phased W y B t)*Q t - tr2 (Q 0*Resolution.bracket A B) • Q t‖ ≤
      (1+16*π*M^2)*(2*‖A‖*‖B‖)*ε := by
  obtain ⟨hd,he⟩ := bracket_local w ha hb
  rw [he]
  exact (scalar p w h hd ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bracket_norm A B) (by positivity)) p.positive.le)
end

end Response

end FCI.Bose.Spin
