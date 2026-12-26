module

public import FCI.Bose.Canonical.Occupation

/-!
# Two spectator removals with no many-body operator-norm bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

open Hol

theorem pair_bound {f g : ι → ℂ} (hf : Short f) (hg : Short g)
    (h₁ : Free (mode K f v)) (h₂ : Free (mode K g v)) :
    ‖mode K f (mode K g v)‖^2 ≤ 11/5 * ‖v‖^2 + 31/10 * (hit f v + hit g v) := by
  let c := ∑ i, f i * conj (g i)
  have hp : -ip (mode K f v) (c • mode K g v) ≤
      101/100 * (‖mode K f v‖ * ‖mode K g v‖) := by
    rw [mul_left_comm]
    have h := ip_bound (mode K f v) (-(c • mode K g v))
    rw [ip,inner_neg_right,Complex.neg_re,norm_neg,norm_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (overlap_bound hf hg) (norm_nonneg _)) (norm_nonneg _))
  have ht := ip_bound (density K f v) (density K g v)
  rw [overlap_split f g h₂] at ht
  unfold c at hp
  linarith only [hp,ht,density_bound hf h₁,density_bound hg h₂,occupation hf h₁,
    occupation hg h₂,hit_nonneg f v,hit_nonneg g v,sq_nonneg ‖v‖,
    sq_nonneg (‖density K f v‖-‖density K g v‖),sq_nonneg (‖mode K f v‖-‖mode K g v‖)]

theorem den_pair {f g : ι → ℂ} (hf : Short f) (hg : Short g) (hn : n < K) (hv : Below n v) :
    ‖mode K f (mode K g v)‖^2 ≤ 11/5 * ‖v‖^2 + 31/10 * (hit f v + hit g v) :=
  pair_bound hf hg ((hv.mode f).free hn) ((hv.mode g).free hn)

end FCI.Bose.Canonical
