module

public import FCI.LaneRelay

/-!
# A simultaneous encoder with a smaller cost on all unselected labels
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

def Routes (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (r l ε : ℝ) :=
  (∀ i ∈ s, InBox (Routing.span W) (y i)) ∧ ∀ f : ι → Fin W,
    ∃ U, Letters θ c s x y f r l ε (17/(W:ℝ)^4) U

theorem combined_cost (hw : 32768 ≤ W) (hb : 0 < b) (hk : b ≤ W)
    (he : spend p ≤ 2/(b:ℝ)) :
    spend p + spend (program W) ≤ 3/(b:ℝ) ∧
      spend p*(1/(W:ℝ)^4) + spend (program W) ≤ 17/(W:ℝ)^4 := by
  have hh := program_cost hw
  have h₁ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₂ : (b:ℝ) ≤ W := Nat.cast_le.mpr hk
  have h₃ : 15*(W:ℝ) ≤ (W:ℝ)^4 := by
    have hv : (32768:ℝ) ≤ W := by exact_mod_cast hw
    rw [pow_succ]
    gcongr
    exact (show 15 ≤ (W:ℝ) by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have hb' : 0 < (b:ℝ) := by positivity
  have hw' : 0 < (W:ℝ) := hb'.trans_le h₂
  constructor
  · have hl : 15/(W:ℝ)^4 ≤ 1/(b:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hb']; linarith
    exact (add_le_add he (hh.trans hl)).trans_eq (by ring)
  · have ht : spend p ≤ 2 := he.trans (div_le_self (by norm_num) h₁)
    exact (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity :
      0 ≤ 1/(W:ℝ)^4)) hh).trans_eq (by ring)

theorem Guarded.send (h : Guarded L H θ (W^2) m r) (hm : 32768 ≤ m)
    (hu : m ≤ b) (hb : b ≤ W) (hl : 512*l ≤ b)
    (hs : s.card ≤ W^1664) (hx : ∀ i ∈ s, InBox (W^1024) (x i))
    (ha : Apart (b^640) s x) (c : Cell L H) :
    ∃ t ⊆ s, s.card ≤ 2*t.card ∧ ∃ y, Routes θ c t x y W r l (3/(b:ℝ)) := by
  have hw : 32768 ≤ W := by omega
  have hh := lane_bounds hw
  obtain ⟨t,ht,hc,p,y,hp,hy,hd,hb',he⟩ := Routing.packing (hm.trans hu) hb hs hx ha
  have hk (e : ℕ) (he' : e ∈ p) :
      m ≤ e ∧ e ≤ W^2 ∧ 512*l ≤ e ∧ Routing.fee (W^2) ≤ Routing.fee e*(1/(W:ℝ)^4) := by
    obtain ⟨h₁,h₂⟩ := hb' e he'
    exact ⟨hu.trans h₁,h₂.trans (by omega),hl.trans (Nat.cast_le.mpr h₁),fee_scale (by omega) h₂⟩
  obtain ⟨U,hU,hU'⟩ := Guarded.walk h hp hk (fun i hi =>
    ⟨(hy i hi).1.trans_le hh.2.1,(hy i hi).2.trans_le hh.2.1⟩) c
  obtain ⟨h₁,h₂⟩ := combined_cost hw (by omega) hb he
  refine ⟨t,ht,hc,y,hy,fun f => ?_⟩
  obtain ⟨V,hV⟩ := Guarded.last h hw (hu.trans hb) (hl.trans (Nat.cast_le.mpr hb)) hy hd f c
  have e := letters hU (fun i hi j => hU' _ (remote_gate hw (hy i hi) j (f i) hy)) hV
  exact ⟨_,e.unit,e.ground_mem,fun i hi _ _ hv hn A ht => (e.onLetter i hi hv hn A ht).trans h₁,
    fun i hi _ _ hv hn A ht j hj => (e.offLetter i hi hv hn A ht j hj).trans h₂⟩

end Motion
end FCI.Box
