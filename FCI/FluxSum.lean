module

public import FCI.FluxScalar

/-!
# Summing uniformly bounded localized terms and their commutators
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

abbrev Terms (L H : ℕ) := Cell L H → EndC L H

def total (W : Cell L H → Field L H) (B : Terms L H) (t : Twist) :=
  ∑ x, phased W x (B x) t

theorem sum_bound (h : Budget L H n δ M) {Y : Terms L H}
    (hy : ∀ i, ‖Y i‖ ≤ b) : ‖∑ i, Y i‖ ≤ M*b := by
  classical
  have he : ‖∑ i, Y i‖ ≤ (Fintype.card (Cell L H):ℝ)*b := by
    refine (norm_sum_le ..).trans ((sum_le_sum (s := univ) (fun i _ => hy i)).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  exact he.trans (mul_le_mul_of_nonneg_right h.count ((norm_nonneg _).trans (hy (0))))

variable {Y₁ Y₂ : Terms L H}

structure Localized (R b : ℝ) (Y : Terms L H) : Prop where
  disk : ∀ x, Disk x R (Y x)
  norm : ∀ x, ‖Y x‖ ≤ b

theorem Localized.total_norm (hy : Localized R b Y₁) (w : Flat F W R M)
    (h : Budget L H n δ M) (t : Twist) : ‖total W Y₁ t‖ ≤ M*b :=
  sum_bound h (fun x => (w.norm x _ _).trans (hy.norm x))

omit [NeZero L] [NeZero H] in
theorem total_bracket (W : Cell L H → Field L H) (Y₁ Y₂ : Terms L H) (t : Twist) :
    bracket (total W Y₁ t) (total W Y₂ t) =
      ∑ x, ∑ y, bracket (phased W x (Y₁ x) t) (phased W y (Y₂ y) t) := by
  simp only [bracket,total,sum_mul,mul_sum,sum_sub_distrib]
  rw [sum_comm]

omit [NeZero L] [NeZero H] in
theorem decompose (P X : EndC L H) (Y Z : Terms L H) :
    P * (∑ x, Y x) * P - tr3 (X * ∑ x, Z x) • P =
      ∑ x, (P*Y x*P - tr3 (X*Z x) • P) := by
  rw [mul_sum,sum_mul,mul_sum,map_sum,sum_sub_distrib]
  apply congrArg ((∑ i, P * Y i * P) - ·)
  exact Finset.sum_smul (s := univ) (f := fun x => tr3 (X*Z x)) (x := P)

theorem total_center (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (hy : Localized R b Y₁) (t : Twist) :
    ‖Q t * total W Y₁ t * Q t - tr3 (Q t * total W Y₁ t) • Q t‖ ≤ M*(ε*b) := by
  rw [total,decompose]
  refine sum_bound h (fun x => ?_)
  exact (p.blind _ _ _ ((w.keep x t (hy.disk x)).enlarge (by linarith [p.radius]))).trans
    (mul_le_mul_of_nonneg_left ((w.norm x _ _).trans (hy.norm x)) p.positive.le)

theorem total_scalar (p : Phase F Q δ R ε n) (w : Flat F W R M)
    (h : Budget L H n δ M) (hy : Localized R b Y₁) (hz : Localized R b Y₂)
    (ht : t ∈ Berry.cell) :
    ‖Q t * bracket (total W Y₁ t) (total W Y₂ t) * Q t -
      tr3 (Q 0 * bracket (total W Y₁ 0) (total W Y₂ 0)) • Q t‖ ≤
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

end Flux
end FCI.Box
