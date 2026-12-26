module

public import FCI.Bose.Arc.Pairing
public import FCI.Bose.Spin.Inclusion
public import FCI.Bose.Spin.Translate

/-!
# Exact action on a disk where a single layer carries the spin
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
open Fock (Op BOp)
open Cooling Spin Box
variable {S : Finset ι} {f : ι ↪ κ} {c : ℂ}
    {J : State ι →ₗ[ℂ] State κ} {A : Op ι} {d : ℤ}

theorem raise_sq (i : ι) (v : State ι) :
    ‖Bose.raise i v‖^2 + ‖Bose.lower i v‖^2 = ‖v‖^2 := by
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  rw [← lower_inner,lower_inner i v,lower_raise,raise_lower,inner_sub_left,map_sub,
    inner_re_symm (Fock.occ i v) v,sub_add_cancel]

structure Inserted (f : ι ↪ κ) (S : Finset ι) (c : ℂ) (J : State ι →ₗ[ℂ] State κ) : Prop where
  phase : ‖c‖ = 1
  iso : ∀ v, ‖J v‖ = ‖v‖
  edge : ∀ i ∈ S, ∀ v, Bose.lower (f i) (J v) = c • J (Bose.lower i v)

namespace Inserted
variable (h : Inserted f S c J)
include h

theorem inner (v w : State ι) : ⟪J v,J w⟫_ℂ = ⟪v,w⟫_ℂ :=
  (⟨J,h.iso⟩ : State ι →ₗᵢ[ℂ] State κ).inner_map_map v w

theorem raised {i : ι} (hi : i ∈ S) (v : State ι) :
    Bose.raise (f i) (J v) = conj c • J (Bose.raise i v) := by
  have he := raise_sq (f i) (J v)
  rw [h.edge i hi,norm_smul,h.phase,one_mul,h.iso,h.iso] at he
  have hx : ‖Bose.raise (f i) (J v)‖^2 = ‖Bose.raise i v‖^2 :=
    add_right_cancel (he.trans (raise_sq i v).symm)
  have ha : ⟪conj c • J (Bose.raise i v),Bose.raise (f i) (J v)⟫_ℂ =
      ⟪Bose.raise i v,Bose.raise i v⟫_ℂ := by
    rw [inner_smul_left,starRingEnd_self_apply,← lower_inner,h.edge i hi,inner_smul_left,
      h.inner,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.phase,
      lower_inner i]
    simp
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_conj,h.phase,one_mul,h.iso,hx,ha,
    ← InnerProductSpace.norm_sq_eq_re_inner]
  ring

theorem copies (p : Spin.Fibres f) (ha : Spin.Body S d A) (v : State ι) :
    p.includeOp (boundedOp A) (J v) = c^d • J (A v) := by
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [h.phase]; exact one_ne_zero)
  induction ha generalizing v with
  | zero =>
    change p.includeOp 0 (J v) = _ • J 0
    rw [map_zero,zero_apply,map_zero,smul_zero]
  | one =>
    change p.includeOp 1 (J v) = c^(0:ℤ) • J v
    rw [map_one,one_apply_eq_self,zpow_zero,one_smul]
  | @lower i hi =>
    rw [p.lower_op,zpow_one]
    exact h.edge i hi v
  | @raise i hi =>
    have hr : p.includeOp (boundedOp (Bose.raise i)) = boundedOp (Bose.raise (f i)) := by
      apply ContinuousLinearMap.ext
      intro w
      exact p.ext fun t => (p.read_include _ t w).trans (p.raise t i w).symm
    have hu : conj c = c⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [Complex.conj_mul',h.phase]
      norm_num
    rw [hr,_root_.zpow_neg_one,← hu]
    exact h.raised hi v
  | @smul d A a _ ih =>
    change p.includeOp (a • boundedOp A) (J v) = _ • J (a • A v)
    rw [map_smul,smul_apply,ih,map_smul,smul_comm]
  | @add d A B _ _ ih ig =>
    change p.includeOp (boundedOp A + boundedOp B) (J v) = _ • J (A v + B v)
    rw [map_add,add_apply,ih,ig,map_add,smul_add]
  | @comp d e A B _ _ ih ig =>
    change p.includeOp (boundedOp A * boundedOp B) (J v) = _ • J (A (B v))
    rw [map_mul,mul_apply_eq_comp,ig,map_smul,ih,smul_smul,mul_comm,zpow_add₀ hc]

theorem observe (p : Spin.Fibres f) {X : BOp ι} (ha : Spin.Supported S 0 X) (v : State ι) :
    p.includeOp X (J v) = J (X v) := by
  have hx := h.copies p ha v
  rw [zpow_zero,one_smul] at hx
  exact hx

end Inserted

end FCI.Bose.Canonical.Arc
