module

public import FCI.Bose.Canonical.Binary

/-!
# The exact spin range and the absence of wraparound at the cutoff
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

theorem support_binary (h : ∀ i, down K i (down K i v) = 0) (hs : v s ≠ 0) : binary s := by
  intro i
  by_contra! hi
  have hz := congrArg (fun w : Ket ι K => w (s-tick K i-tick K i)) (h i)
  dsimp only at hz
  rw [down_at,sub_add_cancel,down_at,sub_add_cancel,PiLp.zero_apply] at hz
  have hp : 0 < (s i).val := by omega
  have hne : s i ≠ 0 := by intro h'; simp [h'] at hp
  have hp' : 0 < ((s-tick K i) i).val := by
    simp only [Pi.sub_apply,tick,Pi.single_eq_same,Fin.coe_sub_one,ite_eq_right hne]
    omega
  have hn : rootN s i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
  have hn' : rootN (s-tick K i) i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp')).ne'
  exact (mul_ne_zero hn' (mul_ne_zero hn hs)) hz

theorem spin_range (v : Ket ι (K+2)) (h : ∀ i, down (K+2) i (down (K+2) i v) = 0) :
    ∃ ψ : State ι, includeSpin K ψ = v := by
  let ψ : State ι := WithLp.toLp 2 (fun b => v (digits K b))
  refine ⟨ψ,PiLp.ext fun s => ?_⟩
  by_cases hs : binary s
  · rw [spin_val ψ hs]
    change v (digits K (occupied s)) = _
    rw [write_digits hs]
  · rw [spin_zero ψ hs]
    exact (not_ne_iff.mp (fun hn => hs (support_binary h hn))).symm

omit [Fintype ι] in
theorem step_legal {s : Config ι (K+2)} (h : binary s) (i : ι) :
    ((s+tick (K+2) i) i).val = (s i).val + 1 := by
  have hn : s i ≠ Fin.last (K+2) := by
    intro he
    have hh := h i
    rw [he,Fin.val_last] at hh
    omega
  simp [tick,Fin.val_add_one,hn]

omit [Fintype ι] in
theorem step_illegal (h : ¬binary s) (i : ι) (hr : rootN (s+tick K i) i ≠ 0) :
    ¬binary (s+tick K i) := by
  intro hh
  apply h
  intro j
  have hj := hh j
  by_cases he : j = i
  · subst j
    have hz : s i ≠ Fin.last K := by intro e; simp [rootN,tick,e] at hr
    simp only [Pi.add_apply,tick,Pi.single_eq_same,Fin.val_add_one,ite_eq_right hz] at hj
    omega
  · simpa [tick,he] using hj

end FCI.Bose.Canonical
