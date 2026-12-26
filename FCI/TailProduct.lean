module

public import FCI.SqrtTail

/-!
# Calculus of charge-graded local observables at a fixed decay rate
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Cooling Screen Fock
namespace SqrtTail

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {A B : EndC L H}
  {ν l M N : ℝ} {d e : ℤ}

theorem adj (h : SqrtTail x d ν l M A) :
    SqrtTail x (-d) ν l M (star A) := by
  have he (Y : EndC L H) : ‖star Y‖ = ‖Y‖ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
  refine ⟨h.pos,h.one,(he A).le.trans h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,hb⟩ := h.approx z hz
  exact ⟨_,hy.adj,by rw [← star_sub A Y,he]; exact hb⟩

theorem sub (h : SqrtTail x d ν l M A) (k : SqrtTail x d ν l N B) :
    SqrtTail x d ν l (M+N) (A-B) := by
  refine ⟨h.pos,h.one,(norm_sub_le _ _).trans (add_le_add h.norm k.norm),fun z hz => ?_⟩
  obtain ⟨Y,hy,hb⟩ := h.approx z hz
  obtain ⟨Z,hz,hc⟩ := k.approx z hz
  exact ⟨_,hy.sub hz,by
    rw [show A - B - (Y-Z) = A-Y-(B-Z) by abel,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hb hc)⟩

theorem smul (h : SqrtTail x d ν l M A) (a : ℂ) :
    SqrtTail x d ν l (‖a‖*M) (a • A) := by
  refine ⟨h.pos,h.one,?_,fun z hz => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)
  · obtain ⟨Y,hy,hb⟩ := h.approx z hz
    refine ⟨_,hy.smul a,?_⟩
    rw [← smul_sub a A Y,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem mul (h : SqrtTail x d ν l M A) (k : SqrtTail x e ν l N B) :
    SqrtTail x (d+e) ν l (3*M*N) (A*B) := by
  refine ⟨h.pos,h.one,?_,fun z hz => ?_⟩
  · exact (norm_mul_le A B).trans (mul_le_mul
      (h.norm.trans (le_mul_of_one_le_left h.nn (by norm_num))) k.norm (norm_nonneg _) (by
        exact mul_nonneg (by norm_num) h.nn))
  · obtain ⟨Y,hy,hn,hb⟩ := h.bounded hz
    obtain ⟨Z,hz,hc⟩ := k.approx z hz
    refine ⟨_,hy.mul hz,?_⟩
    rw [show A*B-Y*Z = (A-Y)*B + Y*(B-Z) by rw [sub_mul,mul_sub]; abel]
    refine (norm_add_le ..).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hb k.norm (norm_nonneg _)
        (mul_nonneg h.nn (attenuation_pos ..).le)))
      ((norm_mul_le _ _).trans (mul_le_mul hn hc (norm_nonneg _)
        (mul_nonneg (by norm_num) h.nn)))).trans_eq ?_)
    ring

theorem square (h : SqrtTail x d ν l M A) :
    SqrtTail x 0 ν l (3*M*M) (star A*A) := by
  simpa only [neg_add_cancel] using h.adj.mul h

end SqrtTail
end FCI.Box
