module

public import FCI.ReadPath
public import FCI.CutBudget
public import FCI.ModeTerms

/-!
# Exponential interaction estimates for the physical one-body operator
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

omit [NeZero L] [NeZero H] in
theorem create_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖boundedOp (create i)‖ ≤ 1 := by
  have he : star (boundedOp (ann i)) = boundedOp (create i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact DFunLike.congr_fun ((ContinuousLinearMap.adjoint_toLinearMap
      (boundedOp (ann i))).symm.trans (ann_adj i)) v
  rw [← he,Flow.norm_adj]
  exact ann_bound i

def bilinear (i j : Orb (Cell L H)) : EndC L H := boundedOp (create i) * boundedOp (ann j)

omit [NeZero L] [NeZero H] in
theorem bilinear_bound (i j : Orb (Cell L H)) : ‖bilinear i j‖ ≤ 1 :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (ann_bound j)).trans (create_bound i))

omit [NeZero L] [NeZero H] in
theorem bilinear_support {S : Finset (Cell L H)} {x y : Cell L H}
    (hx : x ∈ S) (hy : y ∈ S) (i j : Fin 2) :
    Supported (sites S) 0 (bilinear (x,i) (y,j)) := by
  have hi : Supported (sites S) (-1) (boundedOp (create (x,i))) :=
    Body.raise (mem_product.mpr ⟨hx,mem_univ _⟩)
  have hj : Supported (sites S) 1 (boundedOp (ann (y,j))) :=
    Body.lower (mem_product.mpr ⟨hy,mem_univ _⟩)
  exact hi.mul hj

abbrev fast (L H : ℕ) [NeZero L] [NeZero H] (hr : 0 < r) := Scale.linear L H hr

theorem series_pair (hr : 0 < r) (y : Cell L H) (i j : Fin 2)
    {z : ℂ} (he : ‖z‖ ≤ decay (5*r) x y * C) :
    Series (fast L H hr) x (decay r x y * C) (z • bilinear (x,i) (y,j)) := by
  have hs := sep_nn x y
  have ha : Supported (sites ((fast L H hr).region x (sep x y))) 0
      (bilinear (x,i) (y,j)) :=
    bilinear_support (inside_center hs x) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩) i j
  refine (Series.atom (d := fast L H hr) hs (ha.smul z)).mono ?_
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
    (bilinear_bound ..)).trans he) (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,decay,decay,← exp_add]
  ring_nf

theorem distribute_dΓ (hr : 0 < r) (hc : 0 ≤ C) {F : Hopping (Cell L H)}
    (hf : ∀ x y i j, ‖F (x,i) (y,j)‖ ≤ decay (5*r) x y * C) :
    Distributed (fast L H hr) (4*volumeSum r*C) (boundedOp (dΓ F)) := by
  let Y := fun (x : Cell L H) (i : Fin 2) (y : Cell L H) (j : Fin 2) =>
    F (x,i) (y,j) • bilinear (x,i) (y,j)
  refine ⟨fun x => ∑ i, ∑ y, ∑ j, Y x i y j,fun x => ?_,?_⟩
  · refine Series.mono (M := ∑ _i : Fin 2, ∑ y, ∑ _j : Fin 2, decay r x y * C)
      (Series.sum (fun i _ => Series.sum fun y _ => Series.sum fun j _ =>
        series_pair hr y i j (hf x y i j))) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← mul_sum,← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right (decay_sum hr x) hc]
  · apply ContinuousLinearMap.ext
    intro v
    change _ = dΓ F v
    simp only [dΓ,Y,bilinear,sum_apply,smul_apply,mul_apply_eq_comp,
      LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Fintype.sum_prod_type]
    rfl

end FCI.Box
