module

public import FCI.Relative

/-!
# Extensive perturbations above the exact ground space

The allowed budget bounds the individual local terms at each cell.
No total operator norm estimate on their sum is required.
-/

@[expose] public section
noncomputable section
open Module Finset
open scoped InnerProductSpace
namespace FCI.Box
open Fock Cooling Level

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist}
    {ν μ δ C l M ε : ℝ} {q : ℕ} {V : Submodule ℂ (Space L H)}
    {Y : Cell L H → EndC L H} {K : Module.End ℂ (Space L H)}

def displaced (t : Twist) (μ : ℝ) (N : ℕ) (Y : Cell L H → EndC L H) :=
  parent L H t μ N + (∑ x, Y x : EndC L H).toLinearMap

theorem Tests.symmetric (h : Tests V ν l M Y) : (displaced t μ N Y).IsSymmetric := by
  refine (Level.symm (parent_hermitian ..)).add ?_
  intro v w
  change ⟪(∑ x, Y x) v,w⟫_ℂ = ⟪v,(∑ x, Y x) w⟫_ℂ
  rw [sum_apply,sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ => symmetric_of_star (h i).2.2 v w

theorem Tests.charge (h : Tests V ν l M Y) : Conserves (displaced t μ N Y) :=
  (physical_conserves _ _ _).add h.conserves

omit [NeZero L] [NeZero H] in
theorem displaced_form (t : Twist) (μ : ℝ) (N : ℕ) (Y : Cell L H → EndC L H)
    (v : Space L H) :
    form (displaced t μ N Y) v = energy (parent L H t μ N) v + ∑ x, Cooling.val (Y x) v := by
  rw [displaced,form_add]
  exact congrArg (energy (parent L H t μ N) v + ·) (map_sum (expectation v) Y univ)

structure Anchored (t : Twist) (N : ℕ) (δ : ℝ) (K : Module.End ℂ (Space L H)) : Prop where
  symmetric : K.IsSymmetric
  charge : Conserves K
  positive : ∀ v, 0 ≤ form K v
  ground_zero : ∀ v ∈ ground L H t N, K v = 0
  lower : ∀ v ∈ (ground L H t N)ᗮ, δ * ‖v‖^2 ≤ form K v

theorem Relative.displace (h : Relative V t N μ ν q C) (hg : ground L H t N ≤ V)
    (hp : ParentLower L H N μ δ) (hd : 0 < δ) (hm : L*H = 3*N) (hs : 36 < L*H)
    (hy : Tests V ν l M Y) (he : C*l^(q+8)*M ≤ 1/2) :
    Anchored t N (δ/2) (displaced t μ N Y) := by
  have hn (v : Space L H) : 0 ≤ energy (parent L H t μ N) v :=
    (mul_nonneg hd.le (sq_nonneg _)).trans (hp.all hm hs t v)
  have hl (v : Space L H) : energy (parent L H t μ N) v / 2 ≤ form (displaced t μ N Y) v := by
    rw [displaced_form]
    linarith only [(abs_le.mp (h v _ _ _ hy)).1,mul_le_mul_of_nonneg_right he (hn v)]
  refine ⟨hy.symmetric,hy.charge,fun v => (div_nonneg (hn v) (by norm_num)).trans (hl v),?_,?_⟩
  · intro v hv
    exact (LinearMap.add_apply ..).trans (by
      rw [parent_kills hm hs hv μ,zero_add]
      exact Kills.total (fun x => (hy x).2.1) v (hg hv))
  · intro v hv
    linarith only [hp t v hv,hl v]

end FCI.Box
