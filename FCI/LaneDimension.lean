module

public import FCI.LaneCost
public import FCI.Labels

/-!
# The hole-space dimension limits strong recordings to a constant times the lost charge
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {θ} {r l : ℝ} {m W n N : ℕ} {w : Space L H}
   {A U V : EndC L H} {p : List ℕ}

open Lanes

variable {X : ι → EndC L H} {f : ι → Fin W} {ε δ τ : ℝ}

variable {j : ℕ}

theorem Routes.dimension [NeZero W] (h : Routes θ c s x y W r l ε)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hW : 32768 ≤ W) (hm : L*H = 3*N) (h₀ : n < N)
    (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1)
    (he : ε ≤ τ^2/2) (ht : τ^2*s.card ≤ ∑ i ∈ s, ‖X i w‖^2)
    (hz : Cooling.val (watch θ c s x y W X) w ≤ s.card) (j : ℕ) :
    (j:ℝ)/3*(τ^2/2*s.card) - Signal.fee j (Fin W)*(3*s.card) ≤
      3*((N-n:ℕ):ℝ)*log ((L:ℝ)*H) := by
  have hr (f : ι → Fin W) : ∃ v ∈ ground L H θ n, ‖v‖ = 1 ∧
      τ^2/2*s.card ≤ ∑ i ∈ s, ‖chosen θ c x y X i (f i) v‖^2 ∧
      (∑ i ∈ s, ∑ a : Fin W, ‖chosen θ c x y X i a v‖^2) ≤ 3*s.card := by
    obtain ⟨U,hu⟩ := h.2 f
    exact ⟨_,hu.ground_mem hw,(unit_vec hu.unit _).trans hn,
      hu.selected hx hw hn he ht,hu.total hx hw hn hW hz⟩
  have hd := Signal.dimension_sq (X := fun i a => chosen θ c x y X i a) j
    (fun i hi a => (station_tail (u := target (y i) a) (hx i hi) θ).norm) hr
  have hf := hd.trans (Nat.cast_le.mpr (ground_holes θ hm h₀) :
    (Module.finrank ℂ (ground L H θ n) : ℝ) ≤ (((L*H)^(3*(N-n)):ℕ):ℝ))
  have hg := log_le_log (exp_pos _) hf
  rw [log_exp,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at hg
  exact hg

def ratePrice (τ : ℝ) := max 1 (360000/τ^2)

theorem price_ge (τ : ℝ) : 1 ≤ ratePrice τ := le_max_left ..

theorem recorded_rate {d u k : ℝ} (ht : 0 < τ) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hj : 1 ≤ j) (hd : d ≤ 10000*j) (hf : 3*Signal.fee j (Fin W) ≤ τ^2/12)
    (he : (j:ℝ)/3*(τ^2/2*k) - Signal.fee j (Fin W)*(3*k) ≤ 3*u*d) :
    k ≤ ratePrice τ*u := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hu)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by linarith)
  have hx := le_mul_of_one_le_left (mul_nonneg (sq_nonneg τ) hk) hj'
  linarith only [he,hx,mul_le_mul_of_nonneg_right hf hk,mul_le_mul_of_nonneg_left hd hu]

end Motion
end FCI.Box
