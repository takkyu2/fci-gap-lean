module

public import FCI.SeriesRemoval

/-!
# A pointwise interaction bound implies the comparison of distances
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]
variable {d : Scale L H r V}

def Distributed (d : Scale L H r V) (M : ℝ) (K : EndC L H) : Prop :=
  ∃ F : Cell L H → EndC L H, (∀ x, Series d x M (F x)) ∧ ∑ x, F x = K

theorem Distributed.neg (h : Distributed d M K) : Distributed d M (-K) := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨fun x => -F x,fun x => (hf x).neg,sum_neg_distrib F⟩

theorem sum_anti {I : Type*} [Fintype I] (F : I → EndC L H) :
    anti (∑ i, F i) = ∑ i, anti (F i) := by
  classical
  suffices h : ∀ S : Finset I, anti (∑ i ∈ S, F i) = ∑ i ∈ S, anti (F i) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,anti,ContinuousLinearMap.star_eq_adjoint,map_zero,sub_zero,smul_zero]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,anti_add,ih]

theorem action_sum {I : Type*} [Fintype I] (F : I → EndC L H) (B : EndC L H) :
    adjointAction (∑ i, F i) B = ∑ i, adjointAction (F i) B := by
  simp only [action,sum_mul,mul_sum,sum_sub_distrib]

def speed (V M : ℝ) := 2*M*V^2

theorem Distributed.remove (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (hd : 0 ≤ D) (hc : Controlled d c D B) (S : Finset (Cell L H)) :
    ∃ Z : EndC L H, Supported (sites Sᶜ) 0 Z ∧ star Z = -Z ∧
      ‖adjointAction K B - adjointAction Z B‖ ≤ speed V M*D*d.mass c S := by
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
    (by positivity : 0 ≤ 2*M*D*V)).trans_eq (by unfold speed; ring)

abbrev Test (L H : ℕ) := {S : Finset (Cell L H) // S.Nonempty}

def spaces (L H : ℕ) (S : Test L H) := away S.val

def cost (d : Scale L H r V) (c : Cell L H) (S : Test L H) := d.mass c S.val

theorem action_preserves (ha : Supported (sites S) 0 A) (hb : Supported (sites S) 0 B) :
    Supported (sites S) 0 (adjointAction A B) := by
  rw [action]
  exact (ha.mul hb).sub (hb.mul ha)

theorem Distributed.compare (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (c : Cell L H) (B : EndC L H) :
    Comparison (spaces L H) (cost d c) (speed V M) B (adjointAction K B) := by
  intro D hd hc S
  obtain ⟨Z,hz,hs,he⟩ := h.remove hk hm hd (c := c) (B := B)
    (fun T ht => hc ⟨T,ht⟩) S.val
  exact ⟨adjointAction Z,fun _ hb => action_preserves hz hb,action_contracts hs,he⟩

end FCI.Radius
