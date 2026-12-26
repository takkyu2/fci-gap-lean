module

public import FCI.Bose.Spin.Reach

/-!
# Cross-twist and one-body comparisons at exponentially small error
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Flow Flow.Resolution

namespace Bounds
variable (p : Bounds)

def drift (L H : ℕ) (δ m : ℝ) :=
  p.prefactor L H * p.noise m * (⌈m⌉₊ * duration δ) + (4^⌈m⌉₊:ℝ)⁻¹

theorem compare (hm : L*H = 2*N) (hg : Isolated L H N μ δ) (h : Test x m A)
    (hx : Clear x (p.reach μ δ*m+m+m)) (t s : Twist) :
    CrossTest (ground L H t N) (ground L H s N) A (p.drift L H δ m) := by
  have he := hg t
  have hl := he.positive
  have hd := zero_le_one.trans h.size
  refine filtered_cross he (fun u hu => parent_kills hu μ) h.norm ⌈m⌉₊
    (mul_nonneg (p.prefactor_nn L H) (p.noise_pos m).le) ?_
  intro u v hu hv z hz
  have ho := (local_parent p.toRate hm t μ).orbit_error (base_nn _ _) he.self (h.series p)
    z (p.reach μ δ*m)
  have hh := p.budget_cone μ hl h.size
  have hy := (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left
      ((abs_of_nonneg hz.1).le.trans hz.2) (p.velocity_pos μ).le)
      (le_refl (p.r/2*(p.reach μ δ*m))))) (mul_nonneg (exp_pos (4*p.r*m)).le p.volume_nn))
  obtain ⟨B,hb,_,hc⟩ := self_approximation (orbit_star he.self h.self z) (ho.trans (hy.trans hh))
  exact p.between (show Dark t N u.val from u.property).low (show Dark s N v.val from v.property)
    hu hv ((orbit_norm he.self A z).trans h.norm) hb hc hx hd (p.noise_seam hd) μ

theorem central (hm : L*H = 2*N) (hg : Isolated L H N μ δ) (h : Test x m A)
    (hl : 30*(p.reach μ δ*m) ≤ L) (hh : 30*(p.reach μ δ*m) ≤ H) (t : Twist) :
    Net.CommutesAt (ground L H t N) A (2*(p.noise m+p.noise m)) := by
  have he := hg t
  have hd := he.positive
  have ho := (local_parent p.toRate hm t μ).smoothen_error (base_nn _ _) he.self hd (h.series p)
    ⌈m⌉₊ (p.reach μ δ*m)
  obtain ⟨B,hb,hs,hc⟩ := self_approximation (smoothen_self he.self h.self δ ⌈m⌉₊)
    (ho.trans (p.budget_cone μ hd h.size))
  have hp := (p.noise_pos m).le
  refine all_hops hm hl hh (one_le_mul_of_one_le_of_one_le (p.reach_ge μ hd) h.size)
    hb hs (add_nonneg hp hp) ?_
  intro u
  have hi := filtered_readout he (fun u hu => parent_kills hu μ) h.norm ⌈m⌉₊ u
  have ht := ((smoothen (boundedOp (hard L H t μ N)) δ A ⌈m⌉₊ - B).le_opNorm u.val).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [sub_apply] at ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hi.trans (mul_le_mul_of_nonneg_right (p.noise_leak m) (norm_nonneg _))) ht)

end Bounds

end FCI.Bose.Spin
