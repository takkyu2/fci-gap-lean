module

public import FCI.Bose.Canonical.Positive

/-!
# Transferring the square estimate by positivity of two defect kernels
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open MeasureTheory Hol
variable {S : Set ℂ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {F G : ℂ × ℂ → ℂ}
variable {b : ℂ → ι → ℂ}

structure Window (b : ℂ → ι → ℂ) (G : ℂ × ℂ → ℂ) : Prop where
  cont : Continuous b
  expansion : ∃ a : ι → ℝ, (∀ i, 79/100 ≤ a i ∧ a i ≤ 1) ∧ G = gram b a

def pristine (b : ℂ → ι → ℂ) (p : ℂ × ℂ) := kernel (b p.1) (b p.2)

theorem pristine_cont (hb : Continuous b) : Continuous (pristine b) := by
  unfold pristine kernel
  fun_prop

def lost (b : ℂ → ι → ℂ) (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  G p - 79/100 * pristine b p

def surplus (b : ℂ → ι → ℂ) (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  (pristine b p - G p) * (G p - 58/100 * pristine b p)

theorem Window.good (h : Window b G) (hs : IsCompact S) :
    PosOn S E (lost b G) ∧ PosOn S E (surplus b G) := by
  obtain ⟨hb,a,ha,rfl⟩ := h
  have h₁ : lost b (gram b a) = gram b (fun i => a i-79/100) := by
    funext p
    rw [lost,gram_sub,gram_const,pristine]
    push_cast
    rfl
  have h₂ : surplus b (gram b a) = fun p =>
      gram b (fun i => 1-a i) p * gram b (fun i => a i-58/100) p := by
    funext p
    rw [surplus,gram_sub,gram_sub,gram_const,gram_const]
    simp [pristine]
  rw [h₁,h₂]
  exact ⟨pos_gram hs hb (fun i => sub_nonneg.mpr (ha i).1),
    pos_times hs (pos_gram hs hb (fun i => sub_nonneg.mpr ((by norm_num :
      (58:ℝ)/100 ≤ 79/100).trans (ha i).1))) (gram_cont hb _) hb
      (fun i => sub_nonneg.mpr (ha i).2)⟩

end FCI.Bose.Canonical
