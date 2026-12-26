module

public import FCI.Readout

/-!
# One error coefficient for all configurations, states and boxes
-/

@[expose] public section
noncomputable section
namespace FCI.Estimate
open Fock Jets Finset

variable {X : Type} {ι : X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {i j : ∀ x, ι x} {U V : ∀ x, ι x → ℂ} {v : ∀ x, State (ι x)} {d : X → ℝ}
    {f : ∀ x, ι x → ℂ → ℂ} {z : ℂ} {b : Scan}

theorem Paid.expense (h : Paid b (atJet f z) i j U V v d)
    (hf : ∀ x k, Differentiable ℂ (f x k)) (ha : Rows (atJet f z))
    (hr : Readout (atJet f z) i j U V) :
    ∃ K ≥ (0:ℝ), ∀ x, Repair.expense (branch (b.read (f x) (v x)))
      (b.which (i x) (j x)) z ≤ K*d x := by
  obtain ⟨h₀,h₁,h₂⟩ := h.spectators ha hr
  obtain ⟨A,hA,ha⟩ := small_sum (range b.r) (fun n hn => h₀ n (mem_range.mp hn))
  obtain ⟨B,hB,hb⟩ := small_sum (range b.u) (fun n hn => h₁ n (mem_range.mp hn))
  obtain ⟨C,hC,hc⟩ := small_sum (range b.w) (fun n hn => h₂ n (mem_range.mp hn))
  refine ⟨A+B+C,by positivity,fun x => ?_⟩
  apply (tag_expense (i x) (j x) b.r b.u b.w (b.diff (hf x) (v x)) z).trans
  simp only [price,occupied,b.iter (hf x),add_mul]
  exact add_le_add (add_le_add (ha x) (hb x)) (hc x)

theorem Paid.loss (h : Paid b (atJet f z) i j U V v d)
    {c : ℂ} (ha : Rows (atJet f c)) :
    ∃ K ≥ (0:ℝ), ∀ x, 1001 * ‖mode (V x) (b.read (f x) (v x) c)‖^2 +
      4 * ‖ann (j x) (ann (i x) (b.read (f x) (v x) c))‖^2 ≤ K*d x := by
  obtain ⟨A,hA,h₁⟩ := small_iff.mp (b.transport (ha.upper h.second) 0)
  obtain ⟨B,hB,h₂⟩ := small_iff.mp (b.transport (ha.double h.both) 0)
  refine ⟨1001*A+4*B,by positivity,fun x => ?_⟩
  rw [add_mul,mul_assoc,mul_assoc 4]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ x) (by norm_num))
    (mul_le_mul_of_nonneg_left (h₂ x) (by norm_num))

end FCI.Estimate
