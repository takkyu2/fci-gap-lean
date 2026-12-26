module

public import FCI.UniformMixing

/-!
# Homogeneous local approximations with a stretched exponential tail

The real parameter l is the square root of the starting radius. All
approximants have the same charge as the observable. No invariance of the
approximants on the ground space is required.
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Cooling Screen Fock

def attenuation (ν z : ℝ) := exp (-ν*z)

theorem attenuation_pos (ν z : ℝ) : 0 < attenuation ν z := exp_pos _

theorem attenuation_le {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) : attenuation ν z ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) hz)

theorem attenuation_mono {ν z w : ℝ} (hν : 0 ≤ ν) (hz : z ≤ w) :
    attenuation ν w ≤ attenuation ν z :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hν))

theorem attenuation_add (ν z w : ℝ) :
    attenuation ν (z+w) = attenuation ν z * attenuation ν w := by
  rw [attenuation,attenuation,attenuation,mul_add,exp_add]

variable {L H : ℕ} [NeZero L] [NeZero H]

structure SqrtTail (x : Cell L H) (d : ℤ) (ν l B : ℝ) (A : EndC L H) : Prop where
  pos : 0 < ν
  one : 1 ≤ l
  norm : ‖A‖ ≤ B
  approx : ∀ z ≥ l, ∃ Y : EndC L H, Supported (sites (inside x (z^2))) d Y ∧
    ‖A-Y‖ ≤ B * attenuation ν (z-l)

namespace SqrtTail
variable {x : Cell L H} {A B : EndC L H} {ν l m M N z : ℝ} {d e : ℤ}

theorem nn (h : SqrtTail x d ν l M A) : 0 ≤ M := (norm_nonneg _).trans h.norm

theorem of_support (hν : 0 < ν) (hl : 1 ≤ l) (ha : Supported (sites (inside x (l^2))) d A)
    (hm : ‖A‖ ≤ M) : SqrtTail x d ν l M A := by
  refine ⟨hν,hl,hm,fun z hz => ⟨A,ha.mono (sites_mono
    (inside_mono (pow_le_pow_left₀ (zero_le_one.trans hl) hz _) x)),?_⟩⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans hm) (attenuation_pos ..).le

theorem mono (h : SqrtTail x d ν l M A) (hl : l ≤ m) (hm : M ≤ N) :
    SqrtTail x d ν m N A := by
  refine ⟨h.pos,h.one.trans hl,h.norm.trans hm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx _ (hl.trans hz)
  exact ⟨Y,hy,he.trans (mul_le_mul hm
    (attenuation_mono h.pos.le (by linarith)) (attenuation_pos ..).le (h.nn.trans hm))⟩

theorem bounded (h : SqrtTail x d ν l M A) (hz : l ≤ z) :
    ∃ Y : EndC L H, Supported (sites (inside x (z^2))) d Y ∧
      ‖Y‖ ≤ 2*M ∧ ‖A-Y‖ ≤ M * attenuation ν (z-l) := by
  obtain ⟨Y,hy,he⟩ := h.approx z hz
  have hh := he.trans (mul_le_of_le_one_right h.nn
    (attenuation_le h.pos.le (sub_nonneg.mpr hz)))
  have hn := norm_le_norm_sub_add Y A
  rw [norm_sub_rev] at hn
  exact ⟨Y,hy,by linarith only [hh,hn,h.norm],he⟩

end SqrtTail
end FCI.Box
