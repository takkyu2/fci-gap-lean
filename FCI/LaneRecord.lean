module

public import FCI.LaneDimension

/-!
# Charge and guard accounting of a full code in the enlarged square
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {D : ℕ}

namespace Motion

open Matrix
variable [NeZero D] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell D D}

variable {θ} {r l : ℝ} {m W n N : ℕ} {w : Space D D}
   {A U V : EndC D D} {p : List ℕ}

open Lanes

variable {X : ι → EndC D D} {f : ι → Fin W} {ε δ τ : ℝ}

open Patch
variable {j : ℕ}

theorem Routes.recorded (h : Routes θ c s x y W r l ε)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hW : 32768 ≤ W) (hm : D*D = 3*N) (ht : 0 < τ)
    (hj : 1 ≤ j) (hd : log ((D:ℝ)*D) ≤ 10000*j) (hf : 3*Signal.fee j (Fin W) ≤ τ^2/12)
    (he : ε ≤ τ^2/2) :
    Recorded θ N s X (watch θ c s x y W X) τ (ratePrice τ) := by
  have : NeZero W := ⟨by omega⟩
  intro n hn v hv h1 ha
  have hz := watch_nn θ c s x y W X v
  have hb : (n:ℝ) ≤ N := by exact_mod_cast hn.le
  have hp := price_ge τ
  rcases le_total (s.card:ℝ) (Cooling.val (watch θ c s x y W X) v) with hk|hk
  · exact hk.trans ((le_add_of_nonneg_left (sub_nonneg.mpr hb)).trans
      (le_mul_of_one_le_left (add_nonneg (sub_nonneg.mpr hb) hz) hp))
  have hr := h.dimension hx hW hm hn hv h1 he ha hk j
  rw [Nat.cast_sub hn.le] at hr
  exact (recorded_rate ht (Nat.cast_nonneg s.card) (sub_nonneg.mpr hb) hj hd hf hr).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) (zero_le_one.trans hp))

theorem Routes.reading (h : Routes θ c s x y W r l ε)
    (hx : ∀ i ∈ s, SqrtTail (place c (x i)) 0 r l 1 (X i))
    (hW : 32768 ≤ W) (hm : D*D = 3*N) (ht : 0 < τ)
    (hj : 1 ≤ j) (hd : log ((D:ℝ)*D) ≤ 10000*j) (hf : 3*Signal.fee j (Fin W) ≤ τ^2/12)
    (he : ε ≤ τ^2/2) {p : Pulse (Space D D)} {e : ι ↪ Cell D D}
    {z : ℝ} {Y : ι → EndC D D} (hy : ∀ i ∈ s, LocalTest (e i) z (Y i))
    (hy' : ∀ i, Patch.meter p θ N (Y i) = X i) :
    Reading p θ N e s Y (watch θ c s x y W X) z τ (ratePrice τ) := by
  refine ⟨hy,watch_conserves _ _ _ hx,fun _ => watch_nn ..,?_⟩
  simp only [hy']
  exact h.recorded hx hW hm ht hj hd hf he

end Motion
end FCI.Box
