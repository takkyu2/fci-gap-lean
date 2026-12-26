module

public import FCI.Indistinguishable

/-!
# Local observables specified by their CAR generators
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B : BOp ι}

theorem carSpace_mul (ha : A ∈ carSpace S) (hb : B ∈ carSpace S) :
    A * B ∈ carSpace S := by
  unfold carSpace at ha hb
  induction ha,hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    exact (hd.mul he).mem
  | zero_left => rw [zero_mul]; exact (carSpace S).zero_mem
  | zero_right => rw [mul_zero]; exact (carSpace S).zero_mem
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (carSpace S).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (carSpace S).add_mem h k
  | smul_left c _ _ _ _ h => rw [smul_mul_assoc]; exact (carSpace S).smul_mem c h
  | smul_right c _ _ _ _ h => rw [mul_smul_comm]; exact (carSpace S).smul_mem c h

theorem adjoin_local {s : Set (BOp ι)} (hg : ∀ B ∈ s, B ∈ carSpace S)
    (ha : A ∈ Algebra.adjoin ℂ s) : A ∈ carSpace S := by
  induction ha using Algebra.adjoin_induction with
  | mem B hb => exact hg B hb
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((Supported.one S).smul r).mem
  | add _ _ _ _ h k => exact (carSpace S).add_mem h k
  | mul _ _ _ _ h k => exact carSpace_mul h k

theorem car_ann {i : ι} (hi : i ∈ S) :
    LinearMap.toContinuousLinearMap (ann i) ∈ carSpace S :=
  Supported.mem (d := 1) (Body.lower hi)

theorem car_create {i : ι} (hi : i ∈ S) :
    LinearMap.toContinuousLinearMap (create i) ∈ carSpace S :=
  Supported.mem (d := -1) (Body.raise hi)

end FCI.Fock
