module

public import FCI.LaneWatch

/-!
# Total true and false label readings on a single transported state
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

theorem Letters.selected (h : Letters θ c s x y f r l ε δ V)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1)
    (he : ε ≤ τ^2/2) (ht : τ^2*s.card ≤ ∑ i ∈ s, ‖X i w‖^2) :
    τ^2/2*s.card ≤ ∑ i ∈ s, ‖chosen θ c x y X i (f i) (V w)‖^2 := by
  have hi (i) (hi : i ∈ s) : ‖X i w‖^2 - ‖chosen θ c x y X i (f i) (V w)‖^2 ≤ ε :=
    (abs_le.mp (h.onLetter i hi hw hn _ (hx i hi))).2
  have hh := sum_le_sum hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  linarith only [hh,ht,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s.card)]

theorem Letters.row (h : Letters θ c s x y f r l ε δ V)
    {i : ι} (hi : i ∈ s) (hx : SqrtTail (place c (x i)) 0 r l 1 A)
    (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1) (hδ : 0 ≤ δ)
    (hW : W*δ ≤ 1) :
    (∑ j : Fin W, ‖station θ c (x i) (target (y i) j) A (V w)‖^2) ≤
      (∑ j : Fin W, ∑ a : Fin W, ‖station θ c (x i) (gate (y i) j a) A w‖^2) + 2 := by
  let u (j a : Fin W) := ‖station θ c (x i) (gate (y i) j a) A w‖^2
  have he (j : Fin W) : ‖station θ c (x i) (target (y i) j) A (V w)‖^2 ≤
      (∑ a, u j a)+δ+(if f i = j then 1 else 0) := by
    have hu : ∀ a ∈ (univ : Finset (Fin W)), 0 ≤ u j a := fun _ _ => sq_nonneg _
    by_cases hj : j = f i
    · rw [hj,ite_eq_left rfl]
      refine le_add_of_nonneg_of_le (add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hδ) ?_
      exact pow_le_one₀ (norm_nonneg _) ((Signal.norm_succ (station_tail hx θ).norm _).trans
        ((unit_vec h.unit _).trans hn).le)
    · rw [ite_eq_right (Ne.symm hj),add_zero]
      refine le_trans ?_ (add_le_add_left (single_le_sum hu (mem_univ (f i))) δ)
      have hh := (abs_le.mp (h.offLetter i hi hw hn _ hx j hj)).1
      unfold u
      linarith only [hh]
  have ht := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_ite_eq,ite_eq_left (mem_univ _)] at ht
  exact ht.trans ((add_le_add_left (add_le_add_right hW _) _).trans_eq
    (by rw [add_assoc,one_add_one_eq_two]))

theorem Letters.total (h : Letters θ c s x y f r l ε (17/(W:ℝ)^4) V)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hw : w ∈ ground L H θ n) (hn : ‖w‖ = 1) (hb : 32768 ≤ W)
    (hz : Cooling.val (watch θ c s x y W X) w ≤ s.card) :
    (∑ i ∈ s, ∑ j : Fin W, ‖chosen θ c x y X i j (V w)‖^2) ≤ 3*s.card := by
  have hh : (32768:ℝ) ≤ W := by exact_mod_cast hb
  have he : (W:ℝ)*(17/(W:ℝ)^4) ≤ 1 := by
    have hw' : 0 < (W:ℝ) := by linarith
    field_simp
    exact (show 17 ≤ (W:ℝ) by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have ht := sum_le_sum fun i hi => h.row hi (hx i hi) hw hn (by positivity) he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  rw [watch_value] at hz
  unfold atGate at hz
  exact ht.trans (by linarith only [hz])

end Motion
end FCI.Box
