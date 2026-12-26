module

public import FCI.Bose.Relax.RadialTerms
public import FCI.ModeTerms

/-!
# Uniformly local expansions of canonical modes and pairs
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}
open Screen
variable {x : Cell L H} {P : Envelope} {f : SiteId L H → ℂ}

theorem depth_one : 1 ≤ capacity := by unfold capacity Design.depth; omega

theorem down_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖toObs (down capacity i)‖ ≤ (capacity:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact word_bound depth_one (complete v) (.inl i)

def mode_terms (hf : Rooted (2*P.r) P.C x f) :
    RadialTerms x P.r 1 (P.M*capacity) (toObs (mode capacity f)) where
  I := SiteId L H
  finite := inferInstance
  op i := f i • toObs (down capacity i)
  ρ i := sep x i.1
  nn i := sep_nn _ _
  supported i := Supported.smul (show Supported (sites (inside x (sep x i.1))) 1
    (toObs (down capacity i)) from
    down_body _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,mem_univ _⟩)) _
  total := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact (mode_apply f v).symm
  cost := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Box.mode_weight hf) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,mul_right_comm (‖f i‖) (exp _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (down_bound i) (norm_nonneg _)) (exp_pos _).le

def RadialTerms.shrink {r M : ℝ} {d : ℤ} {A : Action L H} (a : RadialTerms x r d M A)
    {c : ℂ} (hc : ‖c‖ ≤ 1) : RadialTerms x r d M (c • A) where
  I := a.I
  finite := a.finite
  op i := c • a.op i
  ρ := a.ρ
  nn := a.nn
  supported i := (a.supported i).smul _
  total := by rw [← smul_sum,a.total]
  cost := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) a.cost
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc

def pair_terms (hf : Rooted (2*P.r) P.C x f) :
    RadialTerms x P.r 2 (P.M*capacity*(P.M*capacity)) (toObs (pair capacity f)) := by
  have hc : ‖(Canonical.coeff:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact Canonical.coeff_abs
  exact ((mode_terms hf).product (mode_terms hf)).shrink hc

end FCI.Bose.Relax
