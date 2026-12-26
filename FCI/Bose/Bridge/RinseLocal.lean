module

public import FCI.Bose.Bridge.Rinse

/-!
# Support and intertwining identities for one-site reset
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

theorem rinse_star (i : ι) (X : Bounded ι) : rinse i (star X) = star (rinse i X) := by
  simp only [rinse,sum_apply,Cooling.pull_apply,star_sum,star_mul,star_star,mul_assoc]

theorem rinse_fix (h : Relax.Supported S d X) (hi : i ∉ S) : rinse i X = X := by
  have he (a : Outcome) : Commute X (toObs (reset i a)) := by
    obtain ⟨e,ha⟩ := reset_local (mem_singleton_self i) a
    exact h.commute (show Relax.Supported {i} e _ from ha) (disjoint_singleton_right.mpr hi)
  calc
    _ = rinse i 1 * X := by
      simp only [rinse,sum_apply,Cooling.pull_apply,sum_mul,mul_one]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_assoc,(he a).eq,mul_assoc]
    _ = _ := by rw [rinse_one,one_mul]

theorem rinse_local (i : ι) (h : Relax.Supported S d X) :
    Relax.Supported S d (rinse i X) := by
  by_cases hi : i ∈ S
  · rw [rinse,sum_apply]
    apply Relax.Supported.sum
    intro a _
    rw [Cooling.pull_apply]
    obtain ⟨e,ha⟩ := reset_local hi a
    have he : Relax.Supported S e (toObs (reset i a)) := ha
    simpa only [show -e+d+e = d by omega] using (he.adj.mul h).mul he
  rwa [rinse_fix h hi]

theorem rinse_put (i : ι) {Z : BOp ι} (h : ∀ ψ, X (put ι ψ) = put ι (Z ψ)) (ψ : State ι) :
    rinse i X (put ι ψ) = put ι (Z ψ) := by
  rw [rinse_apply,sum_eq_single none]
  · rw [reset_put,ite_eq_left rfl,h,reset,retain_adj]
    exact (show reset i none (put ι (Z ψ)) = put ι (Z ψ) by rw [reset_put,ite_eq_left rfl])
  · intro a _ ha
    rw [reset_put,ite_eq_right ha,map_zero,map_zero]
  simp

end FCI.Bose.Bridge
