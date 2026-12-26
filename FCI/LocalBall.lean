module

public import FCI.FixedRadius
public import FCI.LocalAlgebra

/-!
# An open norm ball of local physical perturbations
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

open _root_.FCI.Frame
open scoped InnerProductSpace Fin.CommRing

/-- Only the total perturbation has to be self-adjoint and charge conserving. -/
def BallPerturbation (R ε : ℝ) (W : Op (Orb (Cell L H))) :=
  W.IsSymmetric ∧ Conserves W ∧ ∃ Y : Cell L H → EndC L H,
    (∑ x, Y x).toLinearMap = W ∧ ∀ x, ‖Y x‖ ≤ ε ∧
      Y x ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
        ‖Z z‖ ≤ R ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
          (B = boundedOp (ann i) ∨ B = boundedOp (create i))}

variable {R j : ℝ} {W : Op (Orb (Cell L H))}

omit [NeZero L] [NeZero H] in
theorem recover_neutral (ha : Conserves A.toLinearMap) (hb : Supported univ 0 B)
    (he : SameSectors A B) : B = A := by
  have hs := hb.sub ha.supported
  have hz : SameSectors 0 (B-A) := by
    intro n w v hw hv
    rw [zero_apply,inner_zero_right,sub_apply,inner_sub_right,he n w v hw hv,sub_self]
  have hi := hz.norm_le hs
  rwa [norm_zero,norm_le_zero_iff,sub_eq_zero] at hi

theorem BallPerturbation.zero (L H : ℕ) [NeZero L] [NeZero H] (R : ℝ) (h : 0 ≤ ε) :
    BallPerturbation R ε (0 : Op (Orb (Cell L H))) :=
  ⟨by intro v w; simp,by intro v; simp,fun _ => 0,by simp,fun _ =>
    ⟨by rwa [norm_zero],Subalgebra.zero_mem _⟩⟩

theorem BallPerturbation.local (h : BallPerturbation R ε W) (hr : 0 < r)
    (hR : 0 ≤ R) (he : ε*exp (4*r*R) ≤ j) : PathLocal hr j W := by
  obtain ⟨hw,hc,Y,hy,hi⟩ := h
  have ht (x) : Y x ∈ carSpace (sites (inside x R)) := by
    refine adjoin_local ?_ (hi x).2
    rintro B ⟨i,z,hz,hx,hb⟩
    have he : cellOf L H z = i.1-x := by rw [hx,add_sub_cancel_left]; rfl
    have hs : i ∈ sites (inside x R) :=
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sep_le he).trans hz⟩,mem_univ _⟩
    rcases hb with rfl|rfl
    · exact car_ann hs
    · exact car_create hs
  choose F hf hg using fun x => neutral_part (ht x)
  refine ⟨hw,F,fun x => ?_,?_⟩
  · exact (Series.atom (d := fast L H hr) (x := x) hR (hf x)).mono
      ((mul_le_mul_of_nonneg_right (((hg x).norm_le (hf x)).trans (hi x).1) (exp_pos _).le).trans he)
  have hu : (∑ x, Y x) = boundedOp W := ContinuousLinearMap.coe_injective hy
  apply recover_neutral hc (Supported.sum (fun x _ => (hf x).mono (subset_univ _)))
  rw [← hu]
  intro n w v hw hv
  rw [sum_apply,sum_apply,inner_sum,inner_sum]
  exact sum_congr rfl fun x _ => hg x n w v hw hv

theorem BallPerturbation.threshold (hr : 0 < r) (hj : 0 < j) (hR : 0 ≤ R) :
    ∃ ε > 0, ∀ L H [NeZero L] [NeZero H] (W : Op (Orb (Cell L H))),
      BallPerturbation R ε W → PathLocal hr j W :=
  ⟨j/exp (4*r*R),by positivity,fun _ _ _ _ _ h => h.local hr hR
    (div_mul_cancel₀ _ (exp_pos _).ne').le⟩

end FCI.Box
