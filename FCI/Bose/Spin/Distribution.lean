module

public import FCI.Bose.Spin.Removal

/-!
# Spin observables. A pointwise interaction bound implies the comparison of distances
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

def Distributed (d : Scale L H r V) (M : ℝ) (K : EndC L H) : Prop :=
  ∃ F : Cell L H → EndC L H, (∀ x, Series d x M (F x)) ∧ ∑ x, F x = K

theorem Distributed.neg (h : Distributed d M K) : Distributed d M (-K) := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨fun x => -F x,fun x => (hf x).neg,sum_neg_distrib F⟩

theorem Distributed.remove (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (hd : 0 ≤ D) (hc : Controlled d c D B) (S : Finset (Cell L H)) :
    ∃ Z : EndC L H, Supported (sites Sᶜ) 0 Z ∧ star Z = -Z ∧
      ‖adjointAction K B - adjointAction Z B‖ ≤ Radius.speed V M*D*d.mass c S := by
  obtain ⟨F,hf,he⟩ := h
  choose Z hz hs hu using fun x => (hf x).remove hd hc S
  refine ⟨∑ x, Z x,Supported.sum (fun i _ => hz i),?_,?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint,map_sum]; simp only [← ContinuousLinearMap.star_eq_adjoint,hs,sum_neg_distrib]
  have hi : adjointAction K B - adjointAction (∑ x, Z x) B =
      ∑ x, adjointAction (anti (F x) - Z x) B := by
    rw [← action_sum, sum_sub_distrib,← sum_anti,he,anti_fixed hk]
    simp only [action,sub_mul,mul_sub]
    abel
  rw [hi]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => hu i)).trans ?_)
  rw [← mul_sum]
  have hv := d.size
  exact (mul_le_mul_of_nonneg_left (d.joint_sum c S)
    (by positivity : 0 ≤ 2*M*D*V)).trans_eq (by unfold Radius.speed; ring)

def spaces (L H : ℕ) (S : Test L H) := away S.val

theorem action_preserves (ha : Supported (sites S) 0 A) (hb : Supported (sites S) 0 B) :
    Supported (sites S) 0 (adjointAction A B) := by
  rw [action]
  exact (ha.mul hb).sub (hb.mul ha)

theorem Distributed.compare (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (c : Cell L H) (B : EndC L H) :
    Comparison (spaces L H) (cost d c) (Radius.speed V M) B (adjointAction K B) := by
  intro D hd hc S
  obtain ⟨Z,hz,hs,he⟩ := h.remove hk hm hd (c := c) (B := B)
    (fun T ht => hc ⟨T,ht⟩) S.val
  exact ⟨adjointAction Z,fun _ hb => action_preserves hz hb,action_contracts hs,he⟩


end FCI.Bose.Spin
