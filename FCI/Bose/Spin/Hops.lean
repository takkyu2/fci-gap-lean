module

public import FCI.Bose.Spin.Average
public import FCI.Bose.Spin.Remote
public import FCI.SiteBudget
public import FCI.Bose.Short.Tail

/-!
# The spin one-body interaction has an exponentially weighted volume-independent bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {A : EndC L H} {r C μ M : ℝ}

omit [NeZero L] [NeZero H] in
theorem lower_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖boundedOp (Bose.lower i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  rw [one_mul]
  exact lower_contract i ψ

omit [NeZero L] [NeZero H] in
theorem raise_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖boundedOp (Bose.raise i)‖ ≤ 1 := by
  have he : star (boundedOp (Bose.lower i)) = boundedOp (Bose.raise i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact DFunLike.congr_fun ((ContinuousLinearMap.adjoint_toLinearMap
      (boundedOp (Bose.lower i))).symm.trans (lower_adj i)) v
  rw [← he,Flow.norm_adj]
  exact lower_bound i

def bilinear (i j : Orb (Cell L H)) : EndC L H := boundedOp (Bose.raise i) * boundedOp (Bose.lower j)

omit [NeZero L] [NeZero H] in
theorem bilinear_bound (i j : Orb (Cell L H)) : ‖bilinear i j‖ ≤ 1 :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (lower_bound j)).trans (raise_bound i))

omit [NeZero L] [NeZero H] in
theorem bilinear_support {S : Finset (Cell L H)} {x y : Cell L H}
    (hx : x ∈ S) (hy : y ∈ S) (i j : Fin 2) :
    Supported (sites S) 0 (bilinear (x,i) (y,j)) := by
  have hi : Supported (sites S) (-1) (boundedOp (Bose.raise (x,i))) :=
    Body.raise (mem_product.mpr ⟨hx,mem_univ _⟩)
  have hj : Supported (sites S) 1 (boundedOp (Bose.lower (y,j))) :=
    Body.lower (mem_product.mpr ⟨hy,mem_univ _⟩)
  exact hi.mul hj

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

theorem distribute_hop (hr : 0 < r) (hc : 0 ≤ C) {F : Hopping (Cell L H)}
    (hf : ∀ x y i j, ‖F (x,i) (y,j)‖ ≤ decay (5*r) x y * C) :
    Distributed (fast L H hr) (4*volumeSum r*C) (boundedOp (hop F)) := by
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
    change _ = hop F v
    simp only [hop,Y,bilinear,sum_apply,smul_apply,mul_apply_eq_comp,
      LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Fintype.sum_prod_type]
    rfl


end FCI.Bose.Spin
