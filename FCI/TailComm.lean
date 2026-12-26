module

public import FCI.TailCenter
public import FCI.JumpTail

/-!
# A commutator remains in the same class with gain at long distances
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling Screen Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H}
    {l ν M N : ℝ} {d : ℤ} {A B : EndC L H}

def clearance (l s : ℝ) := max 0 (s/2-l)

theorem clearance_nn (l s : ℝ) : 0 ≤ clearance l s := le_max_left _ _

theorem clearance_le {l s : ℝ} (hl : 1 ≤ l) (hs : 0 ≤ s) : clearance l s ≤ s :=
  max_le hs (by linarith)

theorem SqrtTail.commutator_norm (h : SqrtTail x 0 ν l M A) (k : SqrtTail y d ν l N B) :
    ‖A*B-B*A‖ ≤ 6*M*N*attenuation ν (clearance l (rootDist x y)) := by
  have hm := h.nn
  have hn := k.nn
  by_cases he : rootDist x y/2 ≤ l
  · rw [clearance,max_eq_left (sub_nonpos.mpr he),attenuation,mul_zero,Real.exp_zero,mul_one]
    refine (norm_sub_le ..).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h.norm k.norm (norm_nonneg _) hm))
      ((norm_mul_le _ _).trans (mul_le_mul k.norm h.norm (norm_nonneg _) hn))).trans ?_)
    linarith only [mul_nonneg hm hn]
  have hp := (not_le.mp he).le
  obtain ⟨X,hx,h₁,ha⟩ := h.bounded hp
  obtain ⟨Y,hy,hb⟩ := k.approx _ hp
  have hd := sites_disjoint (separate_ball (show 0 < rootDist x y by linarith [h.one]))
  have hc := hx.commute hy hd
  rw [clearance,max_eq_right (sub_nonneg.mpr hp)]
  have hq := mul_nonneg hm (attenuation_pos ν (rootDist x y/2-l)).le
  have hr := mul_nonneg hn (attenuation_pos ν (rootDist x y/2-l)).le
  have hh : A*B-B*A = (A-X)*B + X*(B-Y) - (B*(A-X)+(B-Y)*X) := by
    rw [sub_mul,mul_sub,mul_sub,sub_mul,hc.eq]
    abel
  rw [hh]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ha k.norm (norm_nonneg _) hq))
      ((norm_mul_le _ _).trans (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)))))
    ((norm_add_le ..).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul k.norm ha (norm_nonneg _) hn))
      ((norm_mul_le _ _).trans (mul_le_mul hb h₁ (norm_nonneg _) hr))))).trans_eq ?_)
  ring

theorem SqrtTail.commutator (h : SqrtTail x 0 ν l M A) (k : SqrtTail y d ν 1 N B) :
    SqrtTail x d ν (l+2*rootDist x y)
      (6*M*N*attenuation ν (clearance l (rootDist x y))) (A*B-B*A) := by
  have k' := k.mono h.one le_rfl
  have h' := h.mono (le_add_of_nonneg_right (rootDist_nn x y)) le_rfl
  have h₁ := h'.mul (k'.move x)
  have h₂ := (k'.move x).mul h'
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  have hh := h₁.sub h₂
  rw [show 3*M*N+3*N*M = 6*M*N by ring] at hh
  exact (hh.spend (clearance_nn ..) (h.commutator_norm k')).mono
    (by linarith [clearance_le h.one (rootDist_nn x y)]) le_rfl

end FCI.Box
