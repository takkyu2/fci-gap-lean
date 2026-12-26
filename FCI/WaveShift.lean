module

public import FCI.SignalShift

/-!
# Change of one-cell momentum under a real displacement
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
variable (k : Twist) (u v z w : ℂ)

def kick (u : ℂ) : Twist :=
  (-2*(conj (Z (1,0))*u).im,-2*(conj (Z (0,1))*u).im)

theorem kick_zero : kick 0 = 0 := by simp [kick]

theorem kick_add : kick (u+v) = kick u + kick v := by
  ext <;> simp [kick,mul_add]

theorem kick_scale (s : ℝ) : kick (s*u) = s • kick u := by
  ext <;> simp [kick,Complex.mul_im] <;> ring

theorem phase_kick (p : Site) : linear p (kick u) = skew (Z p) u := by
  rw [linear_apply,skew_eq]
  simp only [kick,Z,Int.cast_zero,Int.cast_one,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  push_cast
  ring

theorem phase_move (p : Site) :
    phase (k+kick u).1 (k+kick u).2 p =
      phase k.1 k.2 p * Complex.exp (skew (Z p) u) := by
  rw [← phase_kick u p,Frame.phase,Frame.phase,← linear_apply p (k+kick u),← linear_apply p k,map_add,Complex.exp_add,mul_assoc]

theorem unit_offset (p : Site) : offset 1 1 p = Z p := by simp [offset,turn]

theorem mono_factor (p : Site) :
    twistFactor k 1 1 p z = multiplier k.1 k.2 p z := by
  have he := (common_multiplier k (0 : Cell 1 1) p z).symm
  simpa [freq,turn] using he

theorem mono_sends : Sends 1 1 k (k+kick u) u := by
  intro z p
  rw [unit_offset,← skew,mono_factor,mono_factor,multiplier,multiplier,phase_move]
  ring

theorem move_seed (p : Site) :
    Frame.seed (k+kick u).1 (k+kick u).2 p w z =
      shiftAmp u z * conj (shiftAmp u w) * Frame.seed k.1 k.2 p (w+u) (z+u) := by
  simp only [Frame.seed,Frame.wave,phase_move,shiftAmp,← Complex.exp_conj,expo,
    map_sub,map_mul,map_div₀,map_neg,map_add,starRingEnd_self_apply,
    Complex.conj_ofReal,map_ofNat]
  simp only [mul_assoc,← Complex.exp_add]
  rw [mul_left_comm _ (Frame.phase _ _ _)]
  simp only [← Complex.exp_add]
  congr 2
  unfold skew
  push_cast
  linear_combination -Complex.conj_mul' u

theorem move_source :
    source (k+kick u).1 (k+kick u).2 w z =
      shiftAmp u z * conj (shiftAmp u w) * source k.1 k.2 (w+u) (z+u) := by
  simp only [source,move_seed,tsum_mul_left]

end Motion
end FCI.Box
