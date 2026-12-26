module

public import FCI.Guarded

/-!
# Common thresholds for moving tests on large tori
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

variable {θ} {r K : ℝ}

omit [NeZero L] [NeZero H] in
theorem room (h : Fits L H B) (hb : 4 ≤ B) (hk : 1 ≤ K)
    (ha : (max L H:ℕ) ≤ K*(min L H:ℕ)) :
    ∃ d : ℝ, B ≤ d ∧ Schedule.Room L H (32*K) d := by
  have hg : 320*B^2 ≤ min L H := by
    have hl : B^3 ≤ B^1024 := Nat.pow_le_pow_right h.pos (by decide)
    rw [pow_succ' _ 2] at hl
    have ht := Nat.mul_le_mul_right (B^2) hb
    have hh := le_min h.left h.right
    omega
  have hg' : 320*(B:ℝ)^2 ≤ (min L H:ℕ) := by exact_mod_cast hg
  let d := Real.sqrt ((min L H:ℕ)/320)
  have he : d^2 = (min L H:ℕ)/320 := Real.sq_sqrt (by positivity)
  have hbd : (B:ℝ) ≤ d :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hl := (Nat.cast_le (α := ℝ)).mpr (min_le_left L H)
  have hh := (Nat.cast_le (α := ℝ)).mpr (min_le_right L H)
  have hb' : (4:ℝ) ≤ B := by exact_mod_cast hb
  have hl' := (Nat.cast_le (α := ℝ)).mpr (le_max_left L H)
  have hh' := (Nat.cast_le (α := ℝ)).mpr (le_max_right L H)
  refine ⟨d,hbd,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [he]
  unfold extent
  linarith only [hl',hh',ha,hg',hl,hb',le_self_pow₀ (by linarith : (1:ℝ) ≤ B) (by decide : (2:ℕ) ≠ 0)]

theorem uniform_guarded (hk : 1 ≤ K) (hr : 0 < r) :
    ∃ m : ℕ, 32768 ≤ m ∧
      ∀ (L H B : ℕ) [NeZero L] [NeZero H], m ≤ B → Fits L H B →
        (max L H:ℕ) ≤ K*(min L H:ℕ) → ∀ θ, Guarded L H θ B m r := by
  obtain ⟨P⟩ := parameters
  obtain ⟨C,hc,hv⟩ := palette P
  obtain ⟨η,hj,J,hJ,a,link⟩ := MetricPath.uniform
  obtain ⟨b,floor⟩ := uniform_iso_floor
  obtain ⟨e,he⟩ := Schedule.budget P (show 1 ≤ 32*K by linarith) hc hr hj hJ
  let m := 32768+a+b+e
  refine ⟨m,by unfold m; omega,?_⟩
  intro L H B _ _ hm hf ha θ
  have hB : 32768 ≤ B := by unfold m at hm; omega
  have hl := le_self_pow₀ (by omega : 1 ≤ B) (by decide : (1024:ℕ) ≠ 0)
  have hL : m ≤ L := by have := hf.left; omega
  have hH : m ≤ H := by have := hf.right; omega
  obtain ⟨U,hu⟩ := link L H (by unfold m at hL; omega) (by unfold m at hH; omega) θ
  have hfl := floor L H (by unfold m at hL; omega) (by unfold m at hH; omega) θ
  obtain ⟨d,hd,ho⟩ := room hf (by omega) hk ha
  intro ι s x y t l ht htB ht' hy hw c
  obtain ⟨f,hf',hq',hs⟩ := make_schedule hf hv htB (by unfold m at ht; omega) hy hw c
  have hb : (t:ℝ) ≤ d := (Nat.cast_le.mpr htB).trans hd
  refine ⟨f.advance θ P U,⟨f.advance_unit P hu,fun {_ _} hw =>
    f.advance_zero P hu hfl hw,?_⟩,?_⟩
  · intro i hi n w hw' hn A ha'
    obtain ⟨z,hz,hq,hmatch⟩ := hs i hi
    rw [hq,add_sub_cancel_left]
    exact (hmatch.physical hf' hz ho hb ht' hu hj hJ ha' hw' hn).trans
      (he ho (by unfold m at ht; omega) hb)
  · intro p hp he' n w hw' hn A ha'
    have hz : P.Velocity (Z 0) C := hv (0,0) (by constructor <;> decide)
    have hi := ((hq'.guard hf htB hy hp he').physical (larger_gauge hf' hc htB)
      hz ho hd (ht'.trans (Nat.cast_le.mpr htB)) hu hj hJ ha' hw' hn).trans
      (he ho (by unfold m at hm; omega) hd)
    rw [map_zero,translate_zero θ ha'.global] at hi
    exact hi

theorem uniform_motion (hk : 1 ≤ K) (hr : 0 < r) :
    ∃ m : ℕ, 32768 ≤ m ∧
      ∀ (L H B : ℕ) [NeZero L] [NeZero H], m ≤ B → Fits L H B →
        (max L H:ℕ) ≤ K*(min L H:ℕ) → ∀ θ, Ready L H θ B m r := by
  obtain ⟨m,hm,hr'⟩ := uniform_guarded hk hr
  exact ⟨m,hm,fun L H B _ _ hB hf ha θ => Guarded.ready (hr' L H B hB hf ha θ)⟩

end Motion
end FCI.Box
