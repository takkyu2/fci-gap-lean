module

public import FCI.Bose.Bridge.Units
public import FCI.Bose.Bridge.Support

/-!
# Hard-core spin operators inside a canonical site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}

variable {a b : Digit (K+2)} {s : Config ι (K+2)}

theorem unit_illegal (i : ι) (ha : a.val ≤ 1) (b : Digit (K+2)) (ψ : State ι)
    (h : ¬binary s) : unitAt i a b (includeSpin K ψ) s = 0 := by
  rw [unit_val]
  split
  next he =>
    apply spin_zero
    intro ht
    apply h
    intro j
    by_cases hh : j = i
    · rwa [hh,he]
    simpa only [step_ne s _ hh] using ht j
  rfl

theorem unit_lower (i : ι) (K : ℕ) (ψ : State ι) :
    unitAt i 0 1 (includeSpin K ψ) = includeSpin K (lower i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hs : binary s
  · obtain ⟨b,rfl⟩ : ∃ b, digits K b = s := ⟨_,write_digits hs⟩
    rw [unit_val,spin_digits,lower_at]
    by_cases hi : i ∈ b
    · simp [digits,hi]
    have he : digits K b + stepAt i (1-0) = digits K (insert i b) := by
      funext j
      by_cases hj : j = i
      · simp [hj,digits,stepAt,hi]
      · simp [digits,stepAt,hj]
    rw [he,spin_digits]
    simp [digits,hi]
  rw [spin_zero _ hs,unit_illegal i (by simp) _ _ hs]

theorem unit_raise (i : ι) (K : ℕ) (ψ : State ι) :
    unitAt i 1 0 (includeSpin K ψ) = includeSpin K (raise i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hs : binary s
  · obtain ⟨b,rfl⟩ : ∃ b, digits K b = s := ⟨_,write_digits hs⟩
    rw [unit_val,spin_digits,raise_at]
    by_cases hi : i ∈ b
    · have he : digits K b + stepAt i (0-1) = digits K (b.erase i) := by
        funext j
        by_cases hj : j = i
        · simp [hj,digits,stepAt,hi]
        · simp [digits,stepAt,hj]
      rw [he,spin_digits]
      simp [digits,hi]
    simp [digits,hi]
  rw [spin_zero _ hs,unit_illegal i (by simp) _ _ hs]

theorem lift_spin (K : ℕ) (h : Spin.Body S d A) : ∃ X : Act ι (K+2),
    Loss.Body S d X ∧ ∀ ψ, X (includeSpin K ψ) = includeSpin K (A ψ) := by
  induction h with
  | zero => exact ⟨0,.zero _,by simp⟩
  | one => exact ⟨LinearMap.id,.one,by simp⟩
  | @lower i hi => exact ⟨_,by simpa using unit_body hi (0:Digit (K+2)) 1,unit_lower i K⟩
  | @raise i hi => exact ⟨_,by simpa using unit_body hi (1:Digit (K+2)) 0,unit_raise i K⟩
  | smul c _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    exact ⟨_,.smul c hx,by simp [he]⟩
  | add _ _ ih ik =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hf⟩ := ik
    exact ⟨_,.add hx hy,by simp [he,hf]⟩
  | comp _ _ ih ik =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hf⟩ := ik
    exact ⟨_,.comp hx hy,by simp [he,hf]⟩

end FCI.Bose.Bridge
