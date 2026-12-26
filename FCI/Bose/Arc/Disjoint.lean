module

public import FCI.Bose.Arc.Replace

/-!
# An isometry on all spin sectors for independent splittings of each site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Fock (State Sector charge slice slice_sector slices_sum)
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ} {v w : State ι} {u : State κ}

namespace Branch

omit [DecidableEq κ] in
theorem columns (A : Matrix κ ι ℂ) (v w : State ι) :
    ∑ i, ⟪Bose.row (A i) v,Bose.row (A i) w⟫_ℂ = ⟪v,hop (Aᴴ*A) w⟫_ℂ := by
  simp only [row_apply,sum_inner]
  simp only [Bose.hop,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    _root_.inner_sum,inner_smul_left,inner_smul_right,← lower_inner,
    Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,sum_mul,mul_assoc]
  rw [sum_comm (s:=(univ : Finset κ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem empty_inner (hw : Sector 0 w) (v : State ι) :
    ⟪v,w⟫_ℂ = ⟪v ∅,w ∅⟫_ℂ := by
  rw [PiLp.inner_apply,sum_eq_single ∅]
  · intro s _ hs
    change ⟪v s,w s⟫_ℂ = 0
    have he : w s = 0 := Classical.byContradiction fun h => hs (card_eq_zero.mp (hw s h))
    rw [he,inner_zero_right]
  · simp

variable {e : Branch ι κ}

def Pure (e : Branch ι κ) := e.matᴴ * e.mat = 1

theorem Pure.half_inner (h : e.Pure) (hw : Sector n w) (v : State ι) :
    ⟪e.op v,e.op w⟫_ℂ = ⟪v,w⟫_ℂ := by
  induction n generalizing w v with
  | zero => rw [empty_inner (e.sector hw),empty_inner hw,e.empty,e.empty]
  | succ n ih =>
    have he : ⟪e.op v,charge κ (e.op w)⟫_ℂ = ⟪v,charge ι w⟫_ℂ := by
      rw [Net.charge_inner,← one_charge,← show e.matᴴ * e.mat = 1 from h,← columns]
      refine sum_congr rfl fun i _ => ?_
      rw [e.lower,e.lower,e.row,e.row,inner_smul_left,inner_smul_right,inner_smul_left,
        inner_smul_right,ih (lower_sector hw _)]
    rw [(e.sector hw).charge_eq,hw.charge_eq,inner_smul_right,inner_smul_right] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) he

theorem Pure.inner (h : e.Pure) (v w : State ι) : ⟪e.op v,e.op w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [← slices_sum w,map_sum,_root_.inner_sum,_root_.inner_sum]
  exact sum_congr rfl fun i _ => h.half_inner (slice_sector _ _) _

theorem Pure.norm (h : e.Pure) (v : State ι) : ‖e.op v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (e.op v)),InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),
    h.inner,← InnerProductSpace.norm_sq_eq_re_inner,Real.sqrt_sq (norm_nonneg v)]

theorem Pure.inj (h : e.Pure) : Function.Injective e.op :=
  (⟨e.op,h.norm⟩ : State ι →ₗᵢ[ℂ] State κ).injective

omit [Fintype ι] [DecidableEq κ] in
theorem Pure.pick (h : e.Pure) (i : ι) : ∃ j, e.f j = i ∧ e.c j ≠ 0 := by
  by_contra! he
  have e0 (j : κ) : e.mat j i = 0 := by
    by_cases hji : e.f j = i
    · simp [mat,hji,he _ hji]
    simp [mat,hji]
  have hi := congrFun (congrFun (show e.matᴴ * e.mat = 1 from h) i) i
  simp [Matrix.mul_apply,e0] at hi

end Branch

end FCI.Bose.Canonical.Arc
