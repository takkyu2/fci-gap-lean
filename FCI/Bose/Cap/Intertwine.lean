module

public import FCI.Bose.Cap.Padding

/-!
# Exact lowering operators on a smaller occupation box, including its top layer
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}
variable {u : Ket ι c} {d : ℕ}

omit [Fintype ι] in
theorem widen_succ (h : c < K) (s : Config ι c) (i : ι) :
    ((widen h.le s + tick K i) i).val = (s i).val+1 := by
  have he : widen h.le s i ≠ Fin.last K := by
    intro hh
    have hh' : (s i).val = K := congrArg (@Fin.val (K+1)) hh
    omega
  simp only [Pi.add_apply,tick,Pi.single_eq_same,Fin.val_add_one,he,ite_false]
  rfl

omit [Fintype ι] in
theorem widen_tick (h : c < K) (s : Config ι c) (i : ι) (hi : s i ≠ Fin.last c) :
    widen h.le (s + tick c i) = widen h.le s + tick K i := by
  funext j
  apply Fin.ext
  by_cases he : j = i
  · subst j
    rw [widen_succ h]
    simp [widen,tick,Fin.val_add_one,hi]
  simp [widen,tick,he]

theorem pad_down (h : c < K) (u : Ket ι c) (i : ι) :
    down K i (pad h.le u) = pad h.le (down c i u) := by
  refine Limited.ext ((pad_limited h.le u).word (.inl i)) (pad_limited h.le _) h.le ?_
  intro s
  rw [pad_at,down_at,down_at]
  by_cases hi : s i = Fin.last c
  · have he : pad h.le u (widen h.le s + tick K i) = 0 := by
      by_contra hh
      have ht := pad_limited h.le u _ hh i
      rw [widen_succ h,hi,Fin.val_last] at ht
      omega
    rw [he,mul_zero]
    simp [rootN,tick,hi]
  rw [← widen_tick h s i hi,pad_at]
  rfl

omit [DecidableEq ι] in
theorem pad_mark (h : c ≤ K) (i : ι) (g : ℕ → ℝ) (u : Ket ι c) :
    mark K i g (pad h u) = pad h (mark c i g u) := by
  refine Limited.ext ((pad_limited h u).marked i g) (pad_limited h _) h ?_
  intro s
  rw [mark_at,pad_at,pad_at,mark_at]
  rfl

theorem pad_word (h : c < K) (u : Ket ι c) (p : Word ι) :
    lowerWord K p (pad h.le u) = pad h.le (lowerWord c p u) := by
  rcases p with i|⟨i,j⟩ <;> simp only [lowerWord,LinearMap.comp_apply,pad_down h]

theorem pad_detect (h : c < K) (u : Ket ι c) (X : Word ι → ℂ) :
    detect K X (pad h.le u) = pad h.le (detect c X u) := by
  simp only [detect_apply,pad_word h,map_sum,map_smul]

theorem pad_joint {σ : Type} (h : c < K) (u : Ket ι c) (D : σ → Word ι → ℂ)
    (a : ℝ) (z : σ ⊕ ι) : joint K D a z (pad h.le u) = pad h.le (joint c D a z u) := by
  rcases z with z|i
  · exact pad_detect h u (D z)
  exact pad_mark h.le i (gate a) u

end FCI.Bose.Cap
