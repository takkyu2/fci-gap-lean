module

public import FCI.Bose.Spin.PatchRows
public import FCI.Bose.Spin.Inclusion
public import FCI.MotionCAR

/-!
# Changes of spin energy tested against arbitrary exterior states
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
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

def link (i j : κ) : BOp κ := star (boundedOp (Bose.lower i)) * boundedOp (Bose.lower j)

theorem link_bound (i j : κ) : ‖link i j‖ ≤ 1 := by
  refine (norm_mul_le ..).trans ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (lower_bound j)).trans (lower_bound i)

theorem link_adj (i j : κ) : star (link i j) = link j i := by simp [link]

theorem link_support {i j : κ} (hi : i ∈ S) (hj : j ∈ S) : Supported S 0 (link i j) :=
  (show Supported S 1 (boundedOp (Bose.lower i)) from Body.lower hi).adj.mul
    (show Supported S 1 (boundedOp (Bose.lower j)) from Body.lower hj)

theorem link_include (p : Fibres f) (i j : ι) : p.includeOp (link i j) = link (f i) (f j) := by
  rw [link,map_mul,p.include_star,p.lower_op,p.lower_op,link]

theorem second (A : Matrix κ κ ℂ) :
    boundedOp (Bose.hop A) = ∑ i, ∑ j, A i j • link i j := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [boundedOp,LinearMap.coe_toContinuousLinearMap',Bose.hop,sum_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,link,Motion.bAdj,lower_adj,smul_apply,mul_apply_eq_comp,
    LinearMap.comp_apply]
end

section
namespace Change

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι ↪ κ} (q : Change f)

def pick (i j : κ) : ℂ →L[ℝ] ℝ :=
  q.φ.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (link i j)).restrictScalars ℝ)

def both (i j : κ) : ℂ →L[ℝ] ℝ := times f j • q.pick i j

theorem pick_bound (i j : κ) (c : ℂ) : |q.pick i j c| ≤ 4*‖c‖ := by
  refine (q.bound (c • link i j)).trans ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (link_bound ..)) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith [norm_nonneg c])

theorem both_bound (i j : κ) (c : ℂ) : |q.both i j c| ≤ 4*‖c‖ := by
  change |times f j * q.φ (c • link i j)| ≤ _
  rw [abs_mul]
  have ht : |times f j| ≤ 2 := by unfold times; split <;> norm_num
  refine (mul_le_mul ht (q.bound _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [norm_smul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (link_bound ..)) (by norm_num : (0:ℝ) ≤ 2*2)).trans_eq (by ring)

theorem both_in (i j : ι) : q.both (f i) (f j) = q.pick (f i) (f j) := by
  rw [both,times_eq,one_smul]

theorem pick_zero (i : κ) (hi : i ∉ univ.map f) (j : κ) (hj : j ∉ univ.map f) (c : ℂ) :
    q.pick i j c = 0 :=
  q.away ((link_support (S := (univ.map f)ᶜ) (mem_compl.mpr hi) (mem_compl.mpr hj)).smul c)
    disjoint_compl_left

theorem outer {A : Matrix κ κ ℂ} (ha : A.IsHermitian) :
    q.φ (boundedOp (Bose.hop A)) = ∑ i, ∑ j, q.both (f i) j (A (f i) j) := by
  have hs (i j : κ) : q.pick i j (A i j) = q.pick j i (A j i) := by
    change q.φ (A i j • link i j) = q.φ (A j i • link j i)
    have he : star (A i j) = A j i := congrFun (congrFun ha.eq j) i
    rw [← q.adj (A i j • link i j),star_smul,he,link_adj]
  simp only [second,map_sum]
  exact sum_pairs f (fun i j => q.pick i j (A i j)) hs (fun i hi j hj => q.pick_zero i hi j hj _)

theorem inner [DecidableEq ι] (p : Fibres f) (A : Matrix ι ι ℂ) :
    q.φ (p.includeOp (boundedOp (Bose.hop A))) = ∑ i, ∑ j, q.pick (f i) (f j) (A i j) := by
  simp only [second,map_sum,map_smul,link_include]; rfl

end Change
end

section
namespace Change


variable {L H D : ℕ} {f : Cell L H ↪ Cell D D}
    (q : Change (orb f)) (a : Fibres (orb f))

theorem number :
    q.φ (boundedOp (charge (Orb (Cell D D)))) =
      q.φ (a.includeOp (boundedOp (charge (Orb (Cell L H))))) := by
  rw [← one_charge,← one_charge,q.outer Matrix.isHermitian_one,q.inner a]
  simp only [Matrix.one_apply,apply_ite,map_zero,
    sum_ite_eq,mem_univ,ite_true,q.both_in]
end Change
end

namespace Change
theorem expansion (L H : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    boundedOp (hard L H t μ N) =
      boundedOp (Bose.hop (kin L H t)) -
        (μ:ℂ) • (boundedOp (charge (Orb (Cell L H))) - (N:ℂ) • (1 : EndC L H)) := by
  rfl

end Change
end FCI.Bose.Spin.Patch
