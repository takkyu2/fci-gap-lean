module

public import FCI.SeamModel

/-!
# One polynomial budget for all twists and both current components
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

def factor (κ r ρ δ ν : ℝ) := 1+4/δ+r/4*ρ+κ^2+8*κ^4*ν

omit [NeZero L] [NeZero H] in
theorem cell_estimate (hK : (max L H:ℕ) ≤ κ*m) :
    (Fintype.card (Cell L H):ℝ) ≤ κ^2*m^2 := by
  have he := (Nat.cast_le (α := ℝ) |>.mpr (le_max_left L H)).trans hK
  have hf := (Nat.cast_le (α := ℝ) |>.mpr (le_max_right L H)).trans hK
  rw [← mul_pow,sq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul he hf (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans he)

omit [NeZero L] [NeZero H] in
theorem cover (h : Control δ r M ρ b a m n) (hK : (max L H:ℕ) ≤ κ*m) (hm : 1 ≤ m)
    (hd : 0 < δ) (ht : 0 < r) (hv : 0 ≤ ν) :
    let C := factor κ r ρ δ ν * m^4
    Budget L H n δ C ∧ 8*(Fintype.card (Cell L H):ℝ)^2*ν ≤ C := by
  have hρ := h.pos
  have hx : 1 ≤ m^4 := one_le_pow₀ hm
  have hy : m ≤ m^4 := le_self_pow₀ hm (by decide)
  have hz : m^2 ≤ m^4 := pow_le_pow_right₀ hm (by decide)
  have hh : 0 ≤ 4/δ := by positivity
  have hu : 0 ≤ r/4*ρ := by positivity
  have hw : 0 ≤ 8*κ^4*ν := by positivity
  have hc := cell_estimate hK
  have he (p : ℝ) (hp : p ≤ factor κ r ρ δ ν) :
      p * m^4 ≤ factor κ r ρ δ ν * m^4 := mul_le_mul_of_nonneg_right hp (by positivity)
  dsimp only
  refine ⟨⟨?_,h.time.trans ?_,?_,hc.trans ?_⟩,?_⟩
  · exact hx.trans (by simpa only [one_mul] using he 1 (by unfold factor; linarith [sq_nonneg κ]))
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy hu).trans (he _ (by unfold factor; linarith [sq_nonneg κ]))
  · exact (le_mul_of_one_le_right hh hx).trans (he _ (by unfold factor; linarith [sq_nonneg κ]))
  · exact (mul_le_mul_of_nonneg_left hz (sq_nonneg κ)).trans (he _ (by unfold factor; linarith))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num : (0:ℝ) ≤ 8)) hv).trans ?_
  exact le_trans (le_of_eq (by ring)) (he (8*κ^4*ν) (by unfold factor; linarith [sq_nonneg κ]))

theorem current_cost (hv : 0 ≤ ν) (hb : 8*(Fintype.card (Cell L H):ℝ)^2*ν ≤ M) :
    4*Fintype.card (Cell L H)*ν ≤ M := by
  have hc : 1 ≤ (Fintype.card (Cell L H):ℝ) := by exact_mod_cast Fintype.card_pos
  exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hv) hb

end Flux
end FCI.Box
