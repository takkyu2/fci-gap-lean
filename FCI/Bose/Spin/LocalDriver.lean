module

public import FCI.Bose.Spin.Flat

/-!
# Decomposition of the transported currents into disk observables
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

structure Localized (R b : ℝ) (Y : Terms L H) : Prop where
  disk : ∀ x, Disk x R (Y x)
  norm : ∀ x, ‖Y x‖ ≤ b

theorem Localized.total_norm (hy : Localized R b Y₁) (w : Flat F W R M)
    (h : Budget L H n δ M) (t : Twist) : ‖total W Y₁ t‖ ≤ M*b :=
  sum_bound h (fun x => (w.norm x _ _).trans (hy.norm x))

omit [NeZero L] [NeZero H] in
theorem decompose (P X : EndC L H) (Y Z : Terms L H) :
    P * (∑ x, Y x) * P - tr2 (X * ∑ x, Z x) • P =
      ∑ x, (P*Y x*P - tr2 (X*Z x) • P) := by
  rw [mul_sum,sum_mul,mul_sum,map_sum,sum_sub_distrib]
  apply congrArg ((∑ i, P * Y i * P) - ·)
  exact Finset.sum_smul (s := univ) (f := fun x => tr2 (X*Z x)) (x := P)

theorem total_center (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (hy : Localized R b Y₁) (t : Twist) :
    ‖Q t * total W Y₁ t * Q t - tr2 (Q t * total W Y₁ t) • Q t‖ ≤ M*(ε*b) := by
  rw [total,decompose]
  refine sum_bound h (fun x => ?_)
  exact (p.blind _ _ _ ((w.keep x t (hy.disk x)).enlarge (by linarith [p.radius]))).trans
    (mul_le_mul_of_nonneg_left ((w.norm x _ _).trans (hy.norm x)) p.positive.le)

theorem total_scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (hy : Localized R b Y₁) (hz : Localized R b Y₂)
    (ht : t ∈ Berry.cell) :
    ‖Q t * Resolution.bracket (total W Y₁ t) (total W Y₂ t) * Q t -
      tr2 (Q 0 * Resolution.bracket (total W Y₁ 0) (total W Y₂ 0)) • Q t‖ ≤
      M*(M*((1+16*π*M^2)*(2*b*b)*ε)) := by
  rw [total_bracket,total_bracket,decompose]
  simp_rw [decompose]
  refine sum_bound h (fun x => sum_bound h (fun y => ?_))
  have he : phased W x (Y₁ x) 0 = Y₁ x := by rw [phased,w.zero,pull_one]
  have hf : phased W y (Y₂ y) 0 = Y₂ y := by rw [phased,w.zero,pull_one]
  rw [he,hf]
  refine (bracket_scalar p w h (hy.disk x) (hz.disk y) ht).trans ?_
  have hb := (norm_nonneg _).trans (hy.norm x)
  have hε := p.positive
  gcongr
  · exact hy.norm x
  · exact hz.norm y
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

namespace Phase

variable (p : Phase F Q δ R ε n) (w : Flat F W R M) (h : Budget L H n δ M)
include p h

theorem atom_size (ha : ‖A‖ ≤ M) (he : ‖driver (F 0) δ A n-B‖ ≤ ε*‖A‖*(n*duration δ)) :
    ‖B‖ ≤ 2*M^2 := by
  have hm := zero_le_one.trans h.one
  have hi := driver_norm (p.reach 0).self p.gap A n
  have ht := duration_pos p.gap
  have hh : ‖driver (F 0) δ A n‖ ≤ M*M := hi.trans (by gcongr; exact h.time)
  have hl : ‖driver (F 0) δ A n - B‖ ≤ 1*M*M :=
    he.trans (by gcongr; exact p.small; exact h.time)
  have hx := norm_le_norm_sub_add B (driver (F 0) δ A n)
  rw [norm_sub_rev] at hx
  linarith only [hx,hl,hh]

include w

theorem atom_approx (hx : Disk x (R/16) A) (ha : ‖A‖ ≤ M)
    (he : ‖driver (F 0) δ A n-B‖ ≤ ε*‖A‖*(n*duration δ)) (t : Twist) :
    ‖driver (F t) δ (phased W x A t) n - phased W x B t‖ ≤ 3*M^4*ε := by
  have hm := zero_le_one.trans h.one
  have ht := duration_pos p.gap
  have hu := p.positive
  have hs : star (phased W x (F 0) t) = phased W x (F 0) t := by
    rw [phased,Flow.pull_star,(p.reach 0).self]
  obtain ⟨hd,hb⟩ := w.remote x t
  have hi := (p.reach t).change (w.keep x t hx) hs hd
  have hl := (w.norm x A t).trans ha
  have hc := (pull_norm (w.unit x t) (driver (F 0) δ A n-B)).trans he
  rw [map_sub,pull_driver (w.unit x t)] at hc
  have hj : 2*‖F t - phased W x (F 0) t‖*(ε*‖phased W x A t‖)*(n*duration δ)^2 ≤
      2*M*(ε*M)*M^2 := by gcongr; exact h.time
  have hk : ε*‖A‖*(n*duration δ) ≤ ε*M*M := by gcongr; exact h.time
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hi.trans hj) (hc.trans hk)).trans ?_)
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4)) hu.le
  linarith only [he']

theorem local_driver (hy : Localized (R/16) M Y₁) :
    ∃ Z, Localized R (2*M^2) Z ∧ ∀ t,
      ‖driver (F t) δ (total W Y₁ t) n - total W Z t‖ ≤ 3*M^5*ε := by
  choose Z hz he using (fun x => (p.reach 0).approximate (hy.disk x))
  refine ⟨Z,⟨hz,fun x => p.atom_size h (hy.norm x) (he x)⟩,fun t => ?_⟩
  rw [total,total,driver_sum,← sum_sub_distrib]
  exact (sum_bound h (fun x => p.atom_approx w h (hy.disk x) (hy.norm x) (he x) t)).trans_eq
    (by ring)

end Phase
end

end Response

end FCI.Bose.Spin
