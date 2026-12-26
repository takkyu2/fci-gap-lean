module

public import FCI.Bose.Spin.AlgebraAt
public import FCI.SeamExtend

/-!
# Every charge-conserving local perturbation admits the same-norm twist extension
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
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)
open Box.Flux (herm_contract)

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}

open Berry
variable {E : Operators L H}

theorem threaded (h : ThreadedChange r ε E) :
    ∃ Y₁, Localized r ε Y₁ ∧ (∀ x, star (Y₁ x) = Y₁ x) ∧ hamiltonian E = total seamUnit Y₁ := by
  obtain ⟨Y₁,hY,he⟩ := h
  refine ⟨Y₁,⟨fun x => disk_iff.mpr (hY x).2.2,fun x => (hY x).1⟩,
    fun x => (hY x).2.1,?_⟩
  funext t
  apply ContinuousLinearMap.coe_injective
  simp only [hamiltonian,he,total,phased,Flow.pull_apply]
  rfl

theorem threaded_zero (h : 0 ≤ ε) :
    ThreadedChange r ε (fun _ => (0 : Module.End ℂ (Space L H))) := by
  refine ⟨fun _ => 0,fun x => ⟨by rwa [norm_zero],by rw [ContinuousLinearMap.star_eq_adjoint,map_zero],
    Supported.conserves (Supported.zero univ 0),Subalgebra.zero_mem _⟩,?_⟩
  intro t
  simp

theorem threaded_data (h : ThreadedChange r ε E) :
    Smooth (fun t => matrixOf (E t)) ∧
    ∀ t, E (turnX t) = E t ∧ E (turnY t) = E t ∧ BallPerturbation r ε (E t) := by
  obtain ⟨Y₁,hy,hs,he⟩ := threaded h
  have hi (t) : E t = (total seamUnit Y₁ t).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (congrFun he t)
  simp only [hi,(total_turn _ _).1,(total_turn _ _).2,true_and]
  refine ⟨total_smooth Y₁,fun t => ?_⟩
  have hd (x) := seam_keep x t (hy.disk x)
  refine ⟨to_symm ?_,Supported.conserves (Supported.sum (S := univ)
    (fun x _ => Supported.mono (hd x) (subset_univ _))),
    fun x => phased seamUnit x (Y₁ x) t,rfl,fun x => ⟨(Box.Flux.seam_norm ..).trans (hy.norm x),
    (disk_iff.mp (hd x)).2⟩⟩
  simp only [total,phased,star_sum,pull_star,hs]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}

open Berry
variable {E : Operators L H}

open scoped InnerProductSpace
open Radius

theorem herm_disk (ha : Disk x r A) : Disk x r (herm A) := by
  have h : Supported (sites (inside x r)) 0 A := ha
  exact (h.add (by simpa only [neg_zero] using h.adj)).smul _

theorem thread_extension {T : Module.End ℂ (Space L H)} (h : BallPerturbation r ε T) :
    ∃ E : Operators L H, ThreadedChange r ε E ∧ E 0 = T := by
  obtain ⟨hs,hc,Y,he,hY⟩ := h
  choose D hd hg using fun x => neutral_part (algebra_spin (show Y x ∈ algebraAt x r from (hY x).2))
  have hD : ∑ x, D x = boundedOp T := by
    have hu : (∑ x, Y x) = boundedOp T := ContinuousLinearMap.coe_injective he
    apply recover_neutral hc (Supported.sum (fun x _ => (hd x).mono (subset_univ _)))
    rw [← hu]
    intro n w v hw hv
    rw [sum_apply,sum_apply,inner_sum,inner_sum]
    exact sum_congr rfl fun x _ => hg x n w v hw hv
  have hi : star (boundedOp T) = boundedOp T := by rw [Motion.bAdj,hs.adjoint_eq]
  let Y₀ := fun x => herm (D x)
  refine ⟨fun t => (total seamUnit Y₀ t).toLinearMap,
    ⟨Y₀,fun x => ⟨(herm_contract _).trans ((neutral_contract (hg x) (hd x)).trans (hY x).1),
      herm_self _,disk_iff.mp (herm_disk (hd x))⟩,fun t => ?_⟩,?_⟩
  · simp only [total,phased,Flow.pull_apply]
  simp only [total,phased,seam_zero,Flow.pull_one,Y₀,sum_herm D hD hi]
  rfl
end

end Response

end FCI.Bose.Spin
