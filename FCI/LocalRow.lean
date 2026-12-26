module

public import FCI.WaveBudget
public import Mathlib.Analysis.Complex.Liouville

/-!
# Local Bargmann rows and their derivatives

The complex argument is measured from the anchor x. Neither the gauge nor
the derivative bound contains an exponential of its absolute location.
-/

@[expose] public section
noncomputable section
open Real Finset Metric
namespace FCI.Box
open _root_.FCI.Frame Fock Harmonic

variable {L H : ℕ}

def localRow (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) (w : ℂ) :=
  (√frameFloor : ℂ) * unscaled θ (loc x) p w

theorem local_diff (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) :
    Differentiable ℂ (localRow θ x p) := by
  unfold localRow unscaled
  apply Differentiable.const_mul
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro k _
  exact (entire _ _ _).const_mul _

def shape (i : Fin 2) (w : ℂ) (t : Twist) :=
  (√frameFloor : ℂ) * ((F t.1 t.2:ℂ)⁻¹ * (c i:ℂ) * theta i t.1 t.2 w)

theorem local_entry (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) (w : ℂ) :
    localRow θ x p w = entry θ (shape p.2 w) x p.1 := by
  simp only [localRow,unscaled,entry,shape,momentum,mul_sum]
  exact sum_congr rfl fun k _ => by ring

structure Rate (r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/160
  inv : Budget r (1000/934) (fun t => (F t.1 t.2:ℂ)⁻¹)
  lower : ∀ i j, Local r (fun t => P t.1 t.2 i j)

theorem some_rate : ∃ r, Rate r := by
  obtain ⟨r,hr,hu,ha,hb⟩ := common_rate
  exact ⟨r,hr,hu,ha,hb⟩

variable {r : ℝ}

theorem Rate.shape_bound (h : Rate r) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ i w, ‖w‖ ≤ R → Budget r C (shape i w) := by
  let A := fun i => ‖(√frameFloor : ℂ)‖ * ((1000/934)*‖(c i:ℂ)‖ * amplitude R)
  have he (i w) (hw : ‖w‖ ≤ R) : Budget r (A i) (shape i w) :=
    (Harmonic.const _ _).mul h.pos.le ((h.inv.mul h.pos.le
      (Harmonic.const r _)).mul h.pos.le (theta_budget h.cap hw i))
  refine ⟨∑ i, |A i|,sum_nonneg fun _ _ => abs_nonneg _,fun i w hw => ?_⟩
  obtain ⟨a,ha,hC⟩ := he i w hw
  exact ⟨a,ha,hC.trans ((le_abs_self _).trans
    (single_le_sum (f := fun i => |A i|) (fun _ _ => abs_nonneg _) (mem_univ i)))⟩

theorem Rate.jets (h : Rate r) (z : ℂ) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist)
      (x : Cell L H) (p : Orb (Cell L H)),
      ‖iteratedDeriv n (localRow θ x p) z‖ ≤ C * decay (r/2) x p.1 := by
  obtain ⟨C,hC,hc⟩ := h.shape_bound (1+‖z‖)
  refine ⟨n.factorial*C,by positivity,fun {L H} _ _ θ x p => ?_⟩
  have hb (w) (hw : w ∈ sphere z 1) :
      ‖localRow θ x p w‖ ≤ decay (r/2) x p.1 * C := by
    rw [local_entry]
    have h' := mem_sphere.mp hw
    rw [dist_eq_norm] at h'
    exact entry_decay h.pos.le (hc _ _ (by linarith [norm_le_norm_sub_add w z])) θ x p.1
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1) (local_diff θ x p).diffContOnCl hb).trans_eq (by
      rw [one_pow,div_one]; ring)

end FCI.Box
