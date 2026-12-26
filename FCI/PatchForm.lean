module

public import FCI.PatchWeight
public import FCI.SampleCooling
public import FCI.Replace
public import FCI.MotionCAR

/-!
# The change of a real expectation as a continuous functional supported at a patch
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {f : ι ↪ κ} {S : Finset κ}

structure Change (f : ι ↪ κ) where
  φ : BOp κ →L[ℝ] ℝ
  bound : ∀ A, |φ A| ≤ 2*‖A‖
  adj : ∀ A, φ (star A) = φ A
  zero : φ 1 = 0
  away : ∀ {S : Finset κ} {A : BOp κ}, Supported S 0 A → Disjoint S (univ.map f) → φ A = 0

variable {L H D : ℕ} {g : Cell L H ↪ Cell D D} {v : Space L H} {w : Space D D}

def changeOf (p : Fibres (orb g)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : Change (orb g) where
  φ := (∑ j, expectation (p.replace v w j)) - expectation w
  bound A := by
    rw [sub_apply,sum_apply]
    refine (abs_sub ..).trans ((add_le_add ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun j _ => val_bound A (p.replace v w j))) (val_bound A w)).trans_eq ?_)
    rw [← mul_sum,p.replace_norm,hv,hw,one_pow,one_mul,mul_one,two_mul]
  adj A := by
    have he (a : Space D D) : expectation a (star A) = expectation a A := by
      change Cooling.val (star A) a = Cooling.val A a
      rw [Cooling.val,Cooling.val,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm a (A a),Complex.conj_re]
    simp only [sub_apply,sum_apply,he]
  zero := by
    rw [sub_apply,sum_apply]
    change (∑ j, Cooling.val 1 (p.replace v w j)) - Cooling.val 1 w = _
    simp only [val_one,p.replace_norm,hv,one_pow,mul_one,sub_self]
  away h he := by
    rw [sub_apply,sum_apply,sub_eq_zero]
    exact p.outside_value h he hv w

theorem change_value (p : Fibres (orb g)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (A) :
    (changeOf p hv hw).φ A = averageValue (p.replace v w) A - Cooling.val A w := by
  simp only [changeOf,sub_apply,sum_apply]; rfl

def link (i j : κ) : BOp κ := star (boundedOp (ann i)) * boundedOp (ann j)

theorem link_bound (i j : κ) : ‖link i j‖ ≤ 1 := by
  refine (norm_mul_le ..).trans ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ann_bound j)).trans (ann_bound i)

theorem link_adj (i j : κ) : star (link i j) = link j i := by simp [link]

theorem link_support {i j : κ} (hi : i ∈ S) (hj : j ∈ S) : Supported S 0 (link i j) :=
  (show Supported S 1 (boundedOp (ann i)) from Body.lower hi).adj.mul
    (show Supported S 1 (boundedOp (ann j)) from Body.lower hj)

theorem link_include (p : Fibres f) (i j : ι) : p.includeOp (link i j) = link (f i) (f j) := by
  rw [link,map_mul,p.include_star,p.lower_op,p.lower_op,link]

theorem second (A : Matrix κ κ ℂ) :
    boundedOp (dΓ A) = ∑ i, ∑ j, A i j • link i j := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [boundedOp,LinearMap.coe_toContinuousLinearMap',dΓ,sum_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,link,Motion.bAdj,ann_adj,smul_apply,mul_apply_eq_comp,
    LinearMap.comp_apply]

end FCI.Box.Patch
