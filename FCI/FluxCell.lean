module

public import FCI.FluxAlong

/-!
# From two local slope bounds to oscillation on the twist cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux


open Berry

def Axis (d : Twist) := d = dx ∨ d = dy

theorem line_bound {f : Twist → ℂ} {d : Twist} {M : ℝ}
    (h : ∀ t, ∃ z : ℂ, Along f d t z ∧ ‖z‖ ≤ M)
    (t : Twist) {s : ℝ} (hs : 0 ≤ s) : ‖f (t+s • d)-f t‖ ≤ M*s := by
  choose v hv hb using h
  let g := fun u : ℝ => f (t+u • d)
  have hd (u) : HasDerivAt g (v (t+u • d)) u := (hv _).move
  have hi := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb (t+u • d))
    (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
  simpa only [g,zero_smul,add_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] using hi

theorem cell_bound {f : Twist → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ d, Axis d → ∀ t, ∃ z : ℂ, Along f d t z ∧ ‖z‖ ≤ M)
    {t : Twist} (ht : t ∈ Berry.cell) : ‖f t-f 0‖ ≤ 4*π*M := by
  have h₁ := line_bound (h dx (.inl rfl)) 0 ht.1.1
  have h₂ := line_bound (h dy (.inr rfl)) (0+t.1 • dx) ht.2.1
  have he : 0 + t.1 • dx + t.2 • dy = t := by ext <;> simp [dx,dy]
  rw [he] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (0+t.1 • dx)) _).trans ?_
  refine ((add_le_add h₂ h₁).trans (add_le_add (mul_le_mul_of_nonneg_left ht.2.2 hm)
    (mul_le_mul_of_nonneg_left ht.1.2 hm))).trans_eq ?_
  push_cast
  ring

end Flux
end FCI.Box
