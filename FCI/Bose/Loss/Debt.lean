module

public import FCI.Bose.Loss.Graded

/-!
# Exact charge production in the Lindblad generator
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}

open Cooling

def deficits (ι : Type) [Fintype ι] [DecidableEq ι] (K N : ℕ) : Obs (Ket ι K) :=
  LinearMap.toContinuousLinearMap ((N:ℂ) • LinearMap.id - particles ι K)

theorem deficit_apply (N : ℕ) (v : Ket ι K) :
    deficits ι K N v = (N:ℂ) • v - particles ι K v := rfl

theorem deficit_symm (N : ℕ) (v w : Ket ι K) :
    ⟪deficits ι K N v,w⟫_ℂ = ⟪v,deficits ι K N w⟫_ℂ := by
  rw [deficit_apply,deficit_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,map_natCast]
  exact congrArg (_-·) (number_symm _ v w)

theorem Body.change {m : ℕ} (h : Body S m A) (N : ℕ) (v : Ket ι K) :
    val (deficits ι K N) (A v) - ip (A v) (A (deficits ι K N v)) = m*‖A v‖^2 := by
  have he : A (deficits ι K N v) = deficits ι K N (A v) - ((m:ℝ):ℂ) • A v := by
    simp only [deficit_apply,map_sub,map_smul,h.charge_rule,Int.cast_natCast,Complex.ofReal_natCast]
    abel
  rw [he,Cooling.val,ip,inner_sub_right,Complex.sub_re,inner_smul_right,Complex.re_ofReal_mul,
    show (⟪A v,A v⟫_ℂ).re = ‖A v‖^2 from ip_self _]
  ring

open Box
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Design} {ε : ℝ}

namespace Buffer
variable (b : Buffer p ε)

theorem exact_loss (N : ℕ) (t : Twist) (v : p.space L H) :
    val ((b.bath L H t).gen (deficits _ _ N)) v =
      ∑ z : b.Idx L H t, (b.amount z:ℝ)*‖b.composed z v‖^2 := by
  rw [Pulse.gen_val _ _ (deficit_symm N),Pulse.gain_val,Pulse.rate_inner,Complex.re_sum,←sum_sub_distrib]
  change (∑ z : b.Idx L H t, (1 * val (deficits _ _ N) (b.composed z v) -
    (((1:ℝ):ℂ) * ⟪b.composed z v,b.composed z (deficits _ _ N v)⟫_ℂ).re)) = _
  refine sum_congr rfl fun z _ => ?_
  rw [one_mul,Complex.ofReal_one,one_mul]
  exact (b.body z).change N v

end Buffer

end FCI.Bose.Loss
