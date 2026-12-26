module

public import FCI.TailProduct

/-!
# Recentering an observable and spending a small norm
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock Screen Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H}
    {l z s ν M N : ℝ} {d : ℤ} {A : EndC L H}

def rootDist (x y : Cell L H) := √(sep x y)

theorem rootDist_nn (x y : Cell L H) : 0 ≤ rootDist x y := sqrt_nonneg _
theorem rootDist_sq (x y : Cell L H) : rootDist x y ^ 2 = sep x y := sq_sqrt (sep_nn ..)
theorem rootDist_symm (x y : Cell L H) : rootDist x y = rootDist y x := by
  rw [rootDist,rootDist,sep_symm]

theorem move_ball (hl : 1 ≤ l) (hz : l+rootDist x y ≤ z) :
    inside y ((z-rootDist x y)^2) ⊆ inside x (z^2) := by
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _,(sep_tri x y w).trans ?_⟩
  refine (add_le_add le_rfl (mem_filter.mp hw).2).trans ?_
  rw [← rootDist_sq]
  nlinarith only [mul_nonneg (rootDist_nn x y) (show 0 ≤ z-rootDist x y by linarith)]

theorem separate_ball (h : 0 < rootDist x y) :
    Disjoint (inside x ((rootDist x y/2)^2)) (inside y ((rootDist x y/2)^2)) := by
  apply disjoint_left.mpr
  intro w hx hy
  have he := sep_tri x w y
  rw [sep_symm w y,← rootDist_sq x y] at he
  nlinarith only [he,(mem_filter.mp hx).2,(mem_filter.mp hy).2,sq_pos_of_pos h]

theorem SqrtTail.move (h : SqrtTail y d ν l M A) (x : Cell L H) :
    SqrtTail x d ν (l+rootDist x y) M A := by
  refine ⟨h.pos,le_add_of_le_of_nonneg h.one (rootDist_nn ..),h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx _ (show l ≤ z-rootDist x y by linarith)
  exact ⟨Y,hy.mono (sites_mono (move_ball h.one hz)),by
    rw [show z-(l+rootDist x y) = z-rootDist x y-l by ring]; exact he⟩

theorem SqrtTail.spend (h : SqrtTail x d ν l M A)
    (hs : 0 ≤ s) (ha : ‖A‖ ≤ M*attenuation ν s) :
    SqrtTail x d ν (l+s) (M*attenuation ν s) A := by
  refine ⟨h.pos,le_add_of_le_of_nonneg h.one hs,ha,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx z (by linarith)
  exact ⟨Y,hy,by rw [mul_assoc,← attenuation_add,show s+(z-(l+s)) = z-l by ring]; exact he⟩

end FCI.Box
