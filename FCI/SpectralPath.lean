module

public import FCI.SpectralMesh

/-!
# Transport over the fixed-range perturbation ball in a fixed physical volume
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}

variable [NeZero L] [NeZero H] {κ μ r ε s : ℝ} {R : ℕ}
    {D : FixedData κ μ δ}

theorem frame_path (ht : D.Tolerance r ε) (hm : D.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ)) (hn : L*H = 3*N) (hR : D.data.R₀ ≤ R)
    (hw : Smooth (fun t => matrixOf (J t)))
    (hp : ∀ t, J (turnX t) = J t ∧ J (turnY t) = J t ∧ LocalChange r ε (J t))
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    CarriesFrame N (width D.data.b L H) δ (fun t => cutPath L H R t μ N (J t) s) := by
  let F := fun (u : ℝ) t => cutPath L H R t μ N (J t) u
  have hd := D.data.gap
  have hq := D.large hm hn
  obtain ⟨he,hg⟩ := D.initial hm hk hn
  have hi (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : Isolated N (width D.data.b L H) δ (F u) := by
    refine ⟨hd,he,(charge_dimension hn hq).trans_le (chargeSpace L H N).finrank_le,
      path_smooth _ _ _ _ hw,fun t => (gridX L H t).path_eq (hp t).1 u,
      fun t => (gridY L H t).path_eq (hp t).2.1 u,?_⟩
    exact fun t => D.island ht hm hk hn t hR (hp t).2.2 hu
  have hf : F 0 = fun t => parent L H t μ N := funext fun t => cutPath_zero ..
  have h₀ : CarriesFrame N (width D.data.b L H) δ (F 0) := by
    rw [hf]
    exact start hg hn hq (hf ▸ hi 0 (by simp))
  have hj := D.data.threshold
  let C := (Fintype.card (Cell L H):ℝ)*D.data.j
  refine subdivision hd (show 0 ≤ C by unfold C; positivity) hi ?_ h₀ s hs
  intro u v t
  have hl := ((D.data.p.truncate L H N R t μ).add (ht L H (J t) (hp t).2.2))
  have hh : PathLocal D.data.p.pos D.data.j
      (truncated L H R t μ N - parent L H t μ N + J t) :=
    ⟨hl.1,hl.2.mono (by linarith only [D.data.radius R hR])⟩
  have hc := (distributed_small hh).smul (v-u)
  rw [Complex.ofReal_sub,sub_smul] at hc
  unfold F cutPath
  rw [add_sub_add_left_eq_sub]
  exact hc

end SpectralBand
end FCI.Box
