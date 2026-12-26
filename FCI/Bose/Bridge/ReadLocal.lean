module

public import FCI.Bose.Bridge.Read

/-!
# Compression preserves support and homogeneous degree
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

theorem get_adj {Z : MapAt ι} (h : ∀ ψ, Z (put ι ψ) = put ι (A ψ)) (v : Room ι) :
    get ι (LinearMap.adjoint Z v) = LinearMap.adjoint A (get ι v) := by
  apply ext_inner_left ℂ
  intro ψ
  rw [get_inner,LinearMap.adjoint_inner_right,h,LinearMap.adjoint_inner_right,get_inner]

theorem get_lower (i : ι) (v : Room ι) :
    get ι (unitAt i 0 1 v) = lower i (get ι v) := by
  have he := get_adj (unit_raise i design.buffer) v
  rwa [unit_adj,raise_adj] at he

theorem get_raise (i : ι) (v : Room ι) :
    get ι (unitAt i 1 0 v) = raise i (get ι v) := by
  have he := get_adj (unit_lower i design.buffer) v
  rwa [unit_adj,lower_adj] at he

theorem get_charge (v : Room ι) :
    get ι (particles ι Relax.capacity v) = charge ι (get ι v) := by
  have he := get_adj (charge_spin (ι:=ι) design.buffer) v
  have hs : LinearMap.adjoint (particles ι Relax.capacity) = particles ι Relax.capacity :=
    LinearMap.IsSymmetric.adjoint_eq (number_symm _)
  have hc : LinearMap.adjoint (charge ι) = charge ι := by rw [Fock.charge,dΓ_adj,Matrix.conjTranspose_one]
  rw [hc] at he
  exact (show get ι (particles ι Relax.capacity v) = get ι (LinearMap.adjoint (particles ι Relax.capacity) v)
    by rw [hs]).trans he

theorem read_supported (h : Relax.Supported S d X) :
    Spin.Supported S d (read X) := by
  apply Local.body
  have hx : Loss.Body S d X.toLinearMap := h
  constructor
  · intro i hi
    have hd : Disjoint ({i} : Finset ι) S := disjoint_singleton_left.mpr hi
    have he (a b : Digit Relax.capacity) (v : Room ι) : unitAt i a b (X v) = X (unitAt i a b v) :=
      (unit_body (mem_singleton_self _) a b).disjoint hx hd v
    constructor
    · intro ψ
      change lower i (read X ψ) = read X (lower i ψ)
      rw [read_apply,← get_lower,he,read_apply]
      exact congrArg (fun z => get ι (X z)) (unit_lower ..)
    intro ψ
    change raise i (read X ψ) = read X (raise i ψ)
    rw [read_apply,← get_raise,he,read_apply]
    exact congrArg (fun z => get ι (X z)) (unit_raise ..)
  intro ψ
  change get ι (X.toLinearMap (put ι (charge ι ψ))) =
    charge ι (get ι (X.toLinearMap (put ι ψ))) + _ • get ι (X.toLinearMap (put ι ψ))
  have hc : put ι (charge ι ψ) = particles ι Relax.capacity (put ι ψ) := (charge_spin ..).symm
  rw [hc,hx.charge_rule,map_add,get_charge,map_smul]

end FCI.Bose.Bridge
