module

public import FCI.Simultaneous

/-!
# Signed local detectors on a fixed hole space

A detector preserves the source space W and kills the reference triplet V.
Neither positivity nor invariance on other hole spaces is imposed.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} {V W : Submodule ℂ (Space L H)} {A B : EndC L H} {c : ℝ}

structure Preserves (V W : Submodule ℂ (Space L H)) (A : EndC L H) : Prop where
  kills : Kills V A
  acts : ∀ v ∈ W, A v ∈ W

theorem Preserves.sub (ha : Preserves V W A) (hb : Preserves V W B) : Preserves V W (A-B) :=
  ⟨fun v hv => by rw [sub_apply,ha.kills v hv,hb.kills v hv,sub_zero],
    fun v hv => W.sub_mem (ha.acts v hv) (hb.acts v hv)⟩

theorem Preserves.smul (ha : Preserves V W A) (r : ℂ) : Preserves V W (r • A) :=
  ⟨ha.kills.smul r,fun v hv => W.smul_mem _ (ha.acts v hv)⟩

theorem Preserves.mul (ha : Preserves V W A) (hb : Preserves V W B) : Preserves V W (A*B) :=
  ⟨fun v hv => by rw [mul_apply_eq_comp,hb.kills v hv,map_zero],
    fun v hv => ha.acts _ (hb.acts v hv)⟩

variable [NeZero L] [NeZero H] {x : Cell L H} {ν l m M : ℝ}

structure Detector (V W : Submodule ℂ (Space L H)) (x : Cell L H) (ν l M : ℝ)
    (A : EndC L H) : Prop extends Preserves V W A where
  symm : star A = A
  tail : SqrtTail x 0 ν l M A

namespace Detector

theorem scale (h : Detector V W x ν l M A) (r : ℝ) :
    Detector V W x ν l (|r| * M) ((r:ℂ) • A) := by
  refine ⟨h.toPreserves.smul _,by rw [star_smul,Complex.star_def,Complex.conj_ofReal,h.symm],?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.tail.smul (r:ℂ)

theorem square (h : Detector V W x ν l M A) :
    Detector V W x ν l (3*M*M) (A*A) := by
  refine ⟨h.toPreserves.mul h.toPreserves,by rw [star_mul,h.symm],?_⟩
  simpa only [zero_add] using h.tail.mul h.tail

theorem sub {N : ℝ} (h : Detector V W x ν l M A) (k : Detector V W x ν l N B) :
    Detector V W x ν l (M+N) (A-B) :=
  ⟨h.toPreserves.sub k.toPreserves,by simpa only [h.symm,k.symm] using! (star_sub A B),h.tail.sub k.tail⟩

theorem mono {N : ℝ} (h : Detector V W x ν l M A) (hl : l ≤ m) (hn : M ≤ N) :
    Detector V W x ν m N A :=
  ⟨h.toPreserves,h.symm,h.tail.mono hl hn⟩

theorem normalize (h : Detector V W x ν l M A) (hm : 0 < M) :
    Detector V W x ν l 1 (((M⁻¹:ℝ):ℂ) • A) := by
  have he := h.scale M⁻¹
  rwa [abs_of_pos (inv_pos.mpr hm),inv_mul_cancel₀ hm.ne'] at he

theorem square_val (h : Detector V W x ν l M A) (v : Space L H) :
    Cooling.val (A*A) v = ‖A v‖^2 := by
  simpa only [h.symm] using Cooling.square_val A v

end Detector
end FCI.Box
