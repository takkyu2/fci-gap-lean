module

public import FCI.MetricDecay

/-!
# Localized jets and the seam factor for the differentiated pair
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Metric Control

def atCell (t : Deformation) (x : Cell L H) (z : ℂ) (n : ℕ) :=
  boundedOp (jets (mLocal t x) z n)

theorem cell_cont (t : Deformation) (x : Cell L H) (n : ℕ) :
    Continuous (fun z => atCell t x z n) :=
  Differentiable.continuous (𝕜 := ℂ)
    fun z => (derivative_mode (mLocal_diff t x) n z).differentiableAt

theorem edge_decay (B : ℝ) :
    ∃ P : Envelope, ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist)
      (x : Cell L H) (z : ℂ), ‖z‖ ≤ B → ∀ i n, n ≤ 1 →
      Nonempty (RadialTerms x P.r 1 P.M (atCell (edge θ i) x z n)) := by
  obtain ⟨p⟩ := control_exists
  let P : Envelope := ⟨p.r/4,max 1 (rowMass (1+B)),by have := p.pos; positivity,le_max_left ..⟩
  refine ⟨P,fun {L H} _ _ θ x z hz i n hn => ⟨mode_terms (P := P) ?_⟩⟩
  intro a
  have hb (w) (hw : w ∈ sphere z 1) :
      ‖mLocal (edge θ i) x a w‖ ≤ decay (p.r/2) x a.1 * rowMass (1+B) := by
    have h' := mem_sphere.mp hw
    rw [dist_eq_norm] at h'
    exact entry_decay p.pos.le (p.bound _ _ _ _ w (by linarith [norm_le_norm_sub_add w z]))
      _ _ _
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1) (mLocal_diff (edge θ i) x a).diffContOnCl hb
  rw [one_pow,div_one,show n.factorial = 1 by interval_cases n <;> rfl,Nat.cast_one,one_mul,
    mul_comm] at he
  rw [show 2*P.r = p.r/2 by change 2*(p.r/4) = _; ring]
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (decay_pos ..).le)

variable [NeZero L] [NeZero H]

theorem mLocal_move_one (t : Deformation) (x : Cell L H) (p : Index L H)
    (s : Site) (w : ℂ) :
    deriv (mLocal t x p) (w+Z s) = bridge t x s w *
      (deriv (mLocal t (land x s) p) w + conj (Z s)*mLocal t (land x s) p w) := by
  have hd := ((mLocal_diff t x p) (w+Z s)).hasDerivAt.comp w ((hasDerivAt_id' w).add_const (Z s))
  have h := (bridge_deriv t x s w).mul ((mLocal_diff t (land x s) p) w).hasDerivAt
  simp only [Function.comp_def,mLocal_move,mul_one] at hd
  rw [hd.unique h]
  ring

end MetricPath
end FCI.Box
