module

public import FCI.Bose.Spin.Complex

/-!
# Support by the physical spin generators
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B : BOp ι}

theorem spinSpace_mul (ha : A ∈ spinSpace S) (hb : B ∈ spinSpace S) :
    A * B ∈ spinSpace S := by
  unfold spinSpace at ha hb
  induction ha,hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    exact (hd.mul he).mem
  | zero_left => rw [zero_mul]; exact (spinSpace S).zero_mem
  | zero_right => rw [mul_zero]; exact (spinSpace S).zero_mem
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (spinSpace S).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (spinSpace S).add_mem h k
  | smul_left c _ _ _ _ h => rw [smul_mul_assoc]; exact (spinSpace S).smul_mem c h
  | smul_right c _ _ _ _ h => rw [mul_smul_comm]; exact (spinSpace S).smul_mem c h

theorem adjoin_local {s : Set (BOp ι)} (hg : ∀ B ∈ s, B ∈ spinSpace S)
    (ha : A ∈ Algebra.adjoin ℂ s) : A ∈ spinSpace S := by
  induction ha using Algebra.adjoin_induction with
  | mem B hb => exact hg B hb
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((Supported.one S).smul r).mem
  | add _ _ _ _ h k => exact (spinSpace S).add_mem h k
  | mul _ _ _ _ h k => exact spinSpace_mul h k

theorem spin_lower {i : ι} (hi : i ∈ S) :
    LinearMap.toContinuousLinearMap (Bose.lower i) ∈ spinSpace S :=
  Supported.mem (d := 1) (Body.lower hi)

theorem spin_raise {i : ι} (hi : i ∈ S) :
    LinearMap.toContinuousLinearMap (Bose.raise i) ∈ spinSpace S :=
  Supported.mem (d := -1) (Body.raise hi)


end FCI.Bose.Spin
