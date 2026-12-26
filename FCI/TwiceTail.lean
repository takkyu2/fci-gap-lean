module

public import FCI.SignalSup

/-!
# The variational error is itself a signed detector with a small norm
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l M δ : ℝ} {x y : Cell L H} {A B : EndC L H} {v : Space L H}

theorem Detector.tangent (h : Detector V W x ν l 1 A)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hn : ‖v‖ = 1) :
    Detector V W x ν l 30 (Signal.tangent A δ v) := by
  have hh : ‖A v‖ ≤ 1 := (A.le_opNorm _).trans (by rw [hn,mul_one]; exact h.tail.norm)
  have hk : |δ*(1-‖A v‖^2)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hd.1 (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hh)))]
    exact (mul_le_of_le_one_right hd.1 (sub_le_self _ (sq_nonneg _))).trans hd.2
  rw [Signal.tangent,star_mul,h.symm]
  apply (h.square.square.sub (h.square.scale _)).mono le_rfl
  linarith only [hk]

theorem SqrtTail.comm_same (h : SqrtTail x 0 ν l 1 A) (k : SqrtTail y 0 ν l M B) :
    SqrtTail x 0 ν (l+2*rootDist x y)
      (6*M*attenuation ν (clearance l (rootDist x y))) (A*B-B*A) := by
  have h' := h.mono (le_add_of_nonneg_right (rootDist_nn x y)) le_rfl
  have hu := (h'.mul (k.move x)).sub ((k.move x).mul h')
  rw [zero_add,show 3*1*M+3*M*1 = 6*M by ring] at hu
  have he := h.commutator_norm k
  rw [mul_one] at he
  exact (hu.spend (clearance_nn ..) he).mono
    (by linarith [clearance_le h.one (rootDist_nn x y)]) le_rfl

theorem Detector.twice (h : Detector V W x ν l 1 A) (k : Detector V W y ν l 30 B) :
    Detector V W x ν (l+2*rootDist x y)
      (1080*attenuation ν (clearance l (rootDist x y))) (Signal.twice A B) := by
  have ha := h.toPreserves
  have hb := k.toPreserves
  have hc := (ha.mul hb).sub (hb.mul ha)
  refine ⟨(ha.mul hc).sub (hc.mul ha),?_,?_⟩
  · rw [Signal.twice,star_sub (A*(A*B-B*A)) ((A*B-B*A)*A),star_mul,star_mul,
      star_sub (A*B) (B*A),star_mul,star_mul,h.symm,k.symm]
    simp only [mul_sub,sub_mul]
    abel
  · have hf := h.tail.comm_same k.tail
    have he := h.tail.mono (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rootDist_nn x y))) le_rfl
    have hh := (he.mul hf).sub (hf.mul he)
    rw [zero_add] at hh
    exact hh.mono le_rfl (le_of_eq (by ring))

end FCI.Box
