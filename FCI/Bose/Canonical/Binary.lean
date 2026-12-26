module

public import FCI.Bose.Canonical.Rows
public import FCI.Bose.Spin

/-!
# The isometric copy of the spin space in the canonical Fock cutoff
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}
open Fock (State)
variable {b : Finset ι} {ψ φ : State ι}

def binary (s : Config ι K) := ∀ i, (s i).val ≤ 1

def occupied (s : Config ι K) := univ.filter (fun i => (s i).val = 1)

def digits (K : ℕ) (b : Finset ι) : Config ι (K+2) := fun i => if i ∈ b then 1 else 0

omit [Fintype ι] in
theorem digits_binary (K : ℕ) (b : Finset ι) : binary (digits K b) := by
  intro i
  by_cases hi : i ∈ b <;> simp [digits,hi]

theorem read_digits (K : ℕ) (b : Finset ι) : occupied (digits K b) = b := by
  apply Finset.ext
  intro i
  simp only [occupied,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ b <;> simp [digits,hi]

theorem digits_injective (K : ℕ) : Function.Injective (digits (ι:=ι) K) :=
  Function.LeftInverse.injective (f:=digits K) (g:=occupied) (read_digits K)

theorem write_digits {s : Config ι (K+2)} (h : binary s) : digits K (occupied s) = s := by
  funext i
  apply Fin.ext
  by_cases he : (s i).val = 1
  · simp [digits,occupied,he]
  · have h0 : (s i).val = 0 := by have := h i; omega
    simp [digits,occupied,h0]

open scoped Classical in
def includeSpin (K : ℕ) : State ι →ₗ[ℂ] Ket ι (K+2) where
  toFun ψ := WithLp.toLp 2 (fun s => if binary s then ψ (occupied s) else 0)
  map_add' ψ φ := by
    apply PiLp.ext; intro s; by_cases hs : binary s <;> simp [hs]
  map_smul' c ψ := by
    apply PiLp.ext; intro s; by_cases hs : binary s <;> simp [hs]

theorem spin_val {s : Config ι (K+2)} (ψ : State ι) (h : binary s) :
    includeSpin K ψ s = ψ (occupied s) := by simp [includeSpin,h]

theorem spin_zero {s : Config ι (K+2)} (ψ : State ι) (h : ¬binary s) :
    includeSpin K ψ s = 0 := by simp [includeSpin,h]

theorem spin_digits (K : ℕ) (ψ : State ι) (b : Finset ι) : includeSpin K ψ (digits K b) = ψ b := by
  rw [spin_val ψ (digits_binary K b),read_digits]

theorem spin_inner (K : ℕ) (ψ φ : State ι) :
    ⟪includeSpin K ψ,includeSpin K φ⟫_ℂ = ⟪ψ,φ⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective (digits K) (digits_injective K) _ _ ?_ ?_
  · intro s hs
    have he : ¬binary s := fun hh => hs ⟨_,write_digits hh⟩
    rw [spin_zero ψ he,inner_zero_left]
  · intro b
    rw [spin_digits,spin_digits]

theorem spin_norm (K : ℕ) (ψ : State ι) : ‖includeSpin K ψ‖ = ‖ψ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (includeSpin K ψ)),InnerProductSpace.norm_sq_eq_re_inner
    (𝕜:=ℂ),spin_inner,← InnerProductSpace.norm_sq_eq_re_inner,Real.sqrt_sq (norm_nonneg ψ)]

theorem spin_inj (K : ℕ) : Function.Injective (includeSpin (ι:=ι) K) := by
  intro ψ φ h
  exact PiLp.ext fun b => by rw [← spin_digits K ψ b,h,spin_digits]

theorem spin_bound (K : ℕ) (ψ : State ι) : Below (Fintype.card ι) (includeSpin K ψ) := by
  intro s hs
  apply spin_zero
  intro h
  have he : count s ≤ ∑ _i : ι, (1:ℕ) := sum_le_sum fun i _ => h i
  exact hs.not_ge (by simpa using he)

end FCI.Bose.Canonical
