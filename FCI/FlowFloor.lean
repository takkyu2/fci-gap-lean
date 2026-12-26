module

public import FCI.NoLeak

/-!
# Differential form estimates relative to the initial Hamiltonian
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ η a : ℝ} {V : Submodule ℂ E} {W : Obs E} {u : E}

/-- The initial gap is twice the spectral cutoff. -/
structure Floor (V : Submodule ℂ E) (Δ : ℝ) (H : Obs E) : Prop where
  pos : 0 < Δ
  self : star H = H
  positive : ∀ v, 0 ≤ Cooling.val H v
  zero : ∀ v ∈ V, H v = 0
  lower : ∀ v ∈ Vᗮ, 2*Δ*‖v‖^2 ≤ Cooling.val H v

/-- Relative estimate up to a small scalar error. The reference scalar is
evaluated on one fixed unit ground vector. -/
def RelativeTo (u : E) (H A : Obs E) (η : ℝ) : Prop :=
  ∀ v, |Cooling.val A v - Cooling.val A u*‖v‖^2| ≤ Cooling.val H v/4 + η*‖v‖^2

def Near (H K : Obs E) (a η : ℝ) : Prop :=
  ∀ v, |Cooling.val K v - a*‖v‖^2 - Cooling.val H v| ≤ Cooling.val H v/4 + η*‖v‖^2

namespace Floor
variable (h : Floor V Δ H)
include h

theorem stable : Stable V H := fun v hv => by rw [h.zero v hv]; exact V.zero_mem

theorem val_zero {v : E} (hv : v ∈ V) : Cooling.val H v = 0 := by
  rw [Cooling.val,h.zero v hv,inner_zero_right,Complex.zero_re]

theorem initial : Separated V Δ H := by
  intro v hv _ w hw hn
  rw [h.val_zero hv]
  have he := h.lower w hw
  rw [hn] at he
  linarith only [he,h.pos]

theorem improved (hk : Near H K a η) (he : η ≤ Δ/8) : Separated V (5*Δ/4) K := by
  intro v hv hn w hw hm
  have hl := h.lower w hw
  have hi := (abs_le.mp (hk w)).1
  have hj := (abs_le.mp (hk v)).2
  rw [h.val_zero hv,hn] at hj
  rw [hm] at hi hl
  linarith only [hl,hi,hj,he]

variable (b : Window Δ) (w : star W = W)

include w in
theorem integrate (hu : u ∈ V) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ η)
    (hy : ∀ r ∈ Set.Icc 0 t, RelativeTo u H (piece b H W r W) η) :
    Near H (rotate b H W t) (Cooling.val (rotate b H W t) u) η := by
  intro v
  let f := fun A : Obs E => Cooling.val A v - Cooling.val A u*‖v‖^2
  have hd (r) : HasDerivAt (fun s => f (rotate b H W s)) (f (piece b H W r W)) r := by
    have hr := rotate_deriv b h.self w h.pos r
    exact (val_deriv hr v).sub ((val_deriv hr u).mul_const _)
  have hb (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      ‖f (piece b H W r W)‖ ≤ Cooling.val H v/4 + η*‖v‖^2 := by
    rw [Real.norm_eq_abs]
    exact hy r hr v
  have hi := (convex_Icc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
  rw [rotate_init b h.self w,show f H = Cooling.val H v by
    unfold f; rw [h.val_zero hu,zero_mul,sub_zero],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1] at hi
  exact hi.trans (mul_le_of_le_one_right
    (add_nonneg (div_nonneg (h.positive v) (by norm_num)) (by positivity)) ht.2)

end Floor
end FCI.Flow
