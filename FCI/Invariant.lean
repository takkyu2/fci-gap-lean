module

public import FCI.Supported

/-!
# Invariance of closed homogeneous operator spaces under the evolution
-/

@[expose] public section
noncomputable section
open Finset Filter NormedSpace
namespace FCI.Cooling
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem evolve_invariant {G : Obs X} {W : Submodule ℂ X}
    (hw : IsClosed (W : Set X)) (h : ∀ x ∈ W, G x ∈ W) (t : ℝ) {x : X} (hx : x ∈ W) :
    evolve G t x ∈ W := by
  have he := (expSeries_hasSum_exp (𝕂 := ℂ) (t • G)).mapL (ContinuousLinearMap.apply ℂ X x)
  refine hw.mem_of_tendsto he (Eventually.of_forall fun s => ?_)
  refine W.sum_mem fun n hn => ?_
  clear hn
  rw [expSeries_apply_eq]
  change (((n.factorial:ℂ)⁻¹) • ((t • G)^n)) x ∈ W
  rw [smul_apply]
  apply W.smul_mem
  clear s
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self]; exact hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,smul_apply,← Complex.coe_smul]
    exact W.smul_mem _ (h _ ih)

end FCI.Cooling

namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {d : ℤ}

theorem Supported.evolve {G : Channel (State ι)}
    (h : ∀ B, Supported S d B → Supported S d (G B)) (t : ℝ)
    {X : BOp ι} (hx : Supported S d X) : Supported S d (Cooling.evolve G t X) :=
  evolve_invariant (W := Supported.space S d) (Supported.closed _ _) h t hx

end FCI.Fock
