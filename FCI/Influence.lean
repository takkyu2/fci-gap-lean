module

public import FCI.LocalDynamics

/-!
# A spatial estimate with a general positive site weight

The bound for restriction to a region uses the weight of its exterior.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {I α : Type*} [Fintype I] [DecidableEq α]
    {G : Obs X} {K : I → Obs X} {S : I → Finset α}

structure Influence (K : I → Obs X) (S : I → Finset α) (x : X)
    (w : I → ℝ) (φ : α → ℝ) (v : ℝ) : Prop where
  speed : 0 ≤ v
  pos : ∀ y, 0 ≤ φ y
  initial : ∀ i, ‖K i x‖ ≤ w i
  zero : ∀ i, w i = 0 → K i = 0
  spend : ∀ i, ‖K i‖ * (∑ y ∈ S i, φ y) ≤ w i
  row : ∀ y, ∑ i ∈ around S y, w i ≤ v * φ y

namespace Influence
variable {x : X} {w : I → ℝ} {φ : α → ℝ} {v t : ℝ}

theorem nn (h : Influence K S x w φ v) (i : I) : 0 ≤ w i :=
  (norm_nonneg _).trans (h.initial i)

theorem weight (h : Influence K S x w φ v) (u : Finset α) :
    ∑ i ∈ touching S u, w i ≤ v * ∑ y ∈ u, φ y := by
  rw [mul_sum]
  exact (incidence h.nn u).trans (sum_le_sum fun y _ => h.row y)

theorem adjacent (h : Influence K S x w φ v) (i : I) :
    ‖K i‖ * (∑ j ∈ touching S (S i), w j) ≤ v * w i := by
  refine (mul_le_mul_of_nonneg_left (h.weight _) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.spend i) h.speed

variable [Fintype α] [CompleteSpace X]

theorem each (h : Influence K S x w φ v) (hd : LocalDynamics G K S)
    (i : I) (ht : 0 ≤ t) : ‖K i (evolve G t x)‖ ≤ w i * exp (2*v*t) :=
  hd.system.propagation h.speed h.initial h.zero h.adjacent i ht

theorem localized (h : Influence K S x w φ v) (hd : LocalDynamics G K S)
    (u : Finset α) (ht : 0 ≤ t) :
    ‖evolve G t x - evolve (withinOp K S u) t x‖ ≤ (∑ y ∈ uᶜ, φ y)*exp (2*v*t) := by
  refine (hd.contract u).deviation ht G x (sum_nonneg fun y _ => h.pos y) ?_
  intro s hs
  have he := hd.split uᶜ
  rw [compl_compl] at he
  rw [he,sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h.each hd i hs.1).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((h.weight _).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.speed]) (sum_nonneg fun y _ => h.pos y))) (exp_pos _).le

end Influence
end FCI.Cooling
