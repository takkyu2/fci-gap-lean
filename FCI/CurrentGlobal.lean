module

public import FCI.CurrentGrowth
public import FCI.SwitchRate
public import FCI.SeamBudget

/-!
# Extensive bounds and compression of currents on the narrow spectral band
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

open Radius
variable {D N₁ C : ℝ}

variable {Δ : ℝ} (w : Filtering.Window Δ)

def extensive (κ ν : ℝ) := 1+w.mass+κ^2*ν

theorem extensive_one (hn : 0 ≤ ν) (hm : 1 ≤ m) (κ : ℝ) :
    1 ≤ extensive w κ ν * m^2 ∧ w.mass ≤ extensive w κ ν * m^2 := by
  have hw := w.mass_nn
  have he : extensive w κ ν ≤ extensive w κ ν * m^2 :=
    le_mul_of_one_le_right (by unfold extensive; positivity) (one_le_pow₀ hm)
  unfold extensive at *
  constructor <;> exact le_trans (by linarith [mul_nonneg (sq_nonneg κ) hn]) he

omit [NeZero L] [NeZero H] in
theorem extensive_card (hn : 0 ≤ ν) (hK : (max L H:ℕ) ≤ κ*m) :
    (Fintype.card (Cell L H):ℝ)*ν ≤ extensive w κ ν * m^2 := by
  refine (mul_le_mul_of_nonneg_right (cell_estimate hK) hn).trans ?_
  have := w.mass_nn
  unfold extensive
  linarith [mul_nonneg (add_nonneg zero_le_one this) (sq_nonneg m)]

theorem current_total (ht : Narrow N δ ε ℓ K V) (hK : (max L H:ℕ) ≤ κ*m)
    (hy : Localized D ν Y₁) (hd : D ≤ ℓ) :
    ‖∑ x, Y₁ x‖ ≤ extensive w κ ν * m^2 ∧
    ∃ z : ℂ, ‖V.starProjection * (∑ x, Y₁ x) * V.starProjection - z • V.starProjection‖ ≤
      ε * (extensive w κ ν * m^2) := by
  have hv := (norm_nonneg _).trans (hy.norm 0)
  have he := extensive_card w hv hK
  have hp := ht.gap.nn
  constructor
  · refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => hy.norm x)).trans ?_)
    simpa only [sum_const,nsmul_eq_mul,card_univ] using he
  refine ⟨tr3 (V.starProjection * ∑ x,Y₁ x),?_⟩
  rw [decompose]
  have hh (x : Cell L H) : ‖V.starProjection*Y₁ x*V.starProjection -
        tr3 (V.starProjection*Y₁ x) • V.starProjection‖ ≤ ε*ν :=
    (ht.local_bound x (Y₁ x) (Submodule.subset_span ⟨0,(hy.disk x).enlarge hd⟩)).trans
      (mul_le_mul_of_nonneg_left (hy.norm x) hp)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => hh x)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hp

end Flux
end FCI.Box
