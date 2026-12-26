module

public import FCI.MotionKit
public import FCI.MotionRowsCost

/-!
# Cauchy estimates for both jets of the differentiated contact
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open MetricPath MetricPath.Control Metric
open Radius (Series Distributed)

namespace Kit
variable (p : Kit) {x : Cell L H} {m B : ℝ} (s : ℝ)

def jetSize (B : ℝ) := rowSum p.jet (rowMass (1+B))

theorem row_nn (B : ℝ) : 0 ≤ rowMass (1+B) :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem jet_nn : 0 ≤ p.jetSize B := rowSum_nn (row_nn B)

theorem jet_row (x : Cell L H) (hz : ‖z‖ ≤ B) {n : ℕ} (hn : n ≤ 1) :
    Nonempty (RadialTerms x p.jet 1 (p.jetSize B) (atCell (isometryData θ) x z n)) := by
  refine ⟨exact_terms p.jet_pos (row_nn B) ?_⟩
  intro a
  have hb (w) (hw : w ∈ sphere z 1) :
      ‖mLocal (isometryData θ) x a w‖ ≤ decay (p.r/2) x a.1 * rowMass (1+B) := by
    have h' := mem_sphere.mp hw
    rw [dist_eq_norm] at h'
    exact entry_decay p.pos.le (p.bound _ θ true _ w (by linarith [norm_le_norm_sub_add w z]))
      θ _ _
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1) (mLocal_diff (isometryData θ) x a).diffContOnCl hb
  rw [one_pow,div_one,show n.factorial = 1 by interval_cases n <;> rfl,Nat.cast_one,one_mul,
    mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (decay_mono (show 2*p.jet ≤ p.r/2 by unfold jet; linarith [p.pos]) _ _) (row_nn B))

theorem changed_jet (hx : Mesh.Clear x m) (hz : ‖z‖ ≤ B) {n : ℕ} (hn : n ≤ 1) :
    Nonempty (RadialTerms x p.jet 1 (toll L H s p.r m * strain v p.r * p.jetSize B)
      (atCell (isometryData (angle L H θ (s*v))) x z n - atCell (isometryData θ) x z n)) := by
  let a := isometryData (angle L H θ (s*v))
  let b := isometryData θ
  let f := fun i => (mLocal a x i - mLocal b x i)
  have e : atCell a x z n - atCell b x z n = boundedOp (jets f z n) := by
    have he (i) : iteratedDeriv n (f i) z =
        iteratedDeriv n (mLocal a x i) z - iteratedDeriv n (mLocal b x i) z := by
      interval_cases n
      · simp [f]
      · rw [iteratedDeriv_one,iteratedDeriv_one,iteratedDeriv_one]
        exact deriv_sub (mLocal_diff a x i z) (mLocal_diff b x i z)
    simp only [atCell,jets,mode,he,sub_smul,sum_sub_distrib,map_sub]
  rw [e,jetSize,rowSum,← mul_assoc]
  have ht := toll_nn (L := L) (H := H) (r := p.r) (m := m) s
  have hr := strain_nn v p.pos.le
  refine ⟨exact_terms p.jet_pos (mul_nonneg (mul_nonneg ht hr) (row_nn B)) ?_⟩
  intro i
  have hb (w) (hw : w ∈ sphere z 1) :
      ‖f i w‖ ≤ toll L H s p.r m * (strain v p.r * rowMass (1+B)) * decay (p.r/8) x i.1 := by
    have h' := mem_sphere.mp hw
    rw [dist_eq_norm] at h'
    exact entry_rate θ v s hx p.pos
      (p.bound _ θ true _ w (by linarith [norm_le_norm_sub_add w z])) _
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1)
    ((mLocal_diff a x i).sub (mLocal_diff b x i)).diffContOnCl hb
  rw [one_pow,div_one,show n.factorial = 1 by interval_cases n <;> rfl,Nat.cast_one,one_mul,
    ← mul_assoc,show p.r/8 = 2*p.jet by unfold jet; ring] at he
  exact he

end Kit

end Motion
end FCI.Box
