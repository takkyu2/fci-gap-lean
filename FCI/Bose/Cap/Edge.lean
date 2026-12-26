module

public import FCI.Bose.Cap.Detector

/-!
# Words crossing the occupation cutoff force a high input occupation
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

def Outside (c : ℕ) (i : ι) (w : Ket ι K) := ∀ s, w s ≠ 0 → c < (s i).val

theorem boundary_scalar {x y u v A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (h₁ : x ≤ A*u) (h₂ : y ≤ A*v) (h₃ : A^4 ≤ B) :
    x*y ≤ u * √(B*v^2) := by
  refine (mul_le_mul h₁ h₂ hy (hx.trans h₁)).trans ?_
  rw [show A*u*(A*v) = u*(A^2*v) by ring]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hu
  rw [mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)

theorem edge_scalar (h : Cut a c) (hv : Limited c v) (hw : Outside c i w)
    (s : Config ι K) (p q : Word ι) :
    ‖⟪lowerWord K p w s,lowerWord K q v s⟫_ℂ‖ ≤ touches i p *
      (‖w (s+jump K p)‖*√(tax a*slot a i v (s+jump K q))) := by
  have hn := touches_nn i p
  by_cases hp : lowerWord K p w s = 0
  · rw [hp,inner_zero_left,norm_zero]; positivity
  by_cases hq : lowerWord K q v s = 0
  · rw [hq,inner_zero_right,norm_zero]; positivity
  simp only [lower_at,mul_eq_zero,not_or] at hp hq
  have he := hw _ hp.2
  have hl := hv _ hq.2
  have hs (j) := (affects hq.1 j).1.trans (hl j)
  obtain ⟨_,hu,ho⟩ := affects hp.1 i
  have ht : i ∈ legs p := by
    by_contra hm
    rw [ho hm] at he
    exact (hs i).not_gt he
  have hr : Within (c+2) (s+jump K p) :=
    fun j => (affects hp.1 j).2.1.trans (Nat.add_le_add_right (hs j) _)
  have hg := (affects hq.1 i).1
  have hb := h.top (n:=((s+jump K q) i).val) (by omega)
  rw [touches,ite_eq_left ht,one_mul,slot,← mul_assoc]
  refine (norm_inner_le_norm ..).trans (boundary_scalar (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) ?_ ?_ hb)
  · rw [lower_at,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using amplitude_le (c:=c+2) (by omega) hr
  · exact (value_le h.pos hv s q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end FCI.Bose.Cap
