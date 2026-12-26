module

public import FCI.Bose.Cap.Top

/-!
# Occupation formulas for the single and double losses
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}

def Within (c : ℕ) (s : Config ι K) : Prop := ∀ i, (s i).val ≤ c
def Limited (c : ℕ) (v : Ket ι K) : Prop := ∀ s, v s ≠ 0 → Within c s

abbrev Word (ι : Type) := ι ⊕ (ι × ι)
variable {p q : Word ι} {s : Config ι K} {c : ℕ}

omit [Fintype ι] [DecidableEq ι] in
def legs (p : Word ι) : Finset ι := by
  classical
  exact Sum.elim (fun i => {i}) (fun a => {a.1,a.2}) p

def jump (K : ℕ) : Word ι → Config ι K
  | .inl i => tick K i
  | .inr (i,j) => tick K i + tick K j

def amplitude (s : Config ι K) : Word ι → ℂ
  | .inl i => rootN (s+tick K i) i
  | .inr (i,j) => rootN (s+tick K i) i * rootN (s+tick K i+tick K j) j

def lowerWord (K : ℕ) : Word ι → Act ι K
  | .inl i => down K i
  | .inr (i,j) => (down K i).comp (down K j)

theorem lower_at (v : Ket ι K) (s : Config ι K) (p : Word ι) :
    lowerWord K p v s = amplitude s p * v (s+jump K p) := by
  rcases p with i|⟨i,j⟩
  · rfl
  simp only [lowerWord,LinearMap.comp_apply,down_at,amplitude,jump,← add_assoc,mul_assoc]

omit [Fintype ι] in
theorem mono_tick (h : rootN (s+tick K i) i ≠ 0) (j : ι) :
    ((s+tick K i) j).val = (s j).val + if j = i then 1 else 0 := by
  have he : s i ≠ Fin.last K := by
    intro e
    simp [rootN,tick,e] at h
  by_cases hj : j = i
  · simp [hj,tick,Fin.val_add_one,he]
  simp [tick,hj]

omit [Fintype ι] in
theorem affects (h : amplitude s p ≠ 0) (i : ι) :
    (s i).val ≤ ((s+jump K p) i).val ∧ ((s+jump K p) i).val ≤ (s i).val + 2 ∧
    (i ∉ legs p → ((s+jump K p) i).val = (s i).val) := by
  rcases p with j|⟨j,k⟩
  · rw [jump,mono_tick (i:=j) h]
    simp only [legs,Sum.elim_inl,mem_singleton]
    split <;> grind
  rw [amplitude,mul_ne_zero_iff] at h
  rw [jump,← add_assoc,mono_tick h.2,mono_tick h.1]
  simp only [legs,Sum.elim_inr,mem_insert,mem_singleton]
  split <;> split <;> grind

omit [Fintype ι] in
theorem amplitude_le (hc : 1 ≤ c) (h : Within c (s+jump K p)) :
    ‖amplitude s p‖ ≤ c := by
  by_cases he : amplitude s p = 0
  · rw [he,norm_zero]; positivity
  have hr {x : Config ι K} (a : ι) (h : (x a).val ≤ c) : ‖rootN x a‖ ≤ √(c:ℝ) := by
    rw [rootN,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_sqrt (Nat.cast_le.mpr h)
  rcases p with i|⟨i,j⟩
  · exact (hr i (h i)).trans (by
      have ht : (1:ℝ) ≤ c := by exact_mod_cast hc
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) c),ht])
  rw [amplitude] at he
  have he := mul_ne_zero_iff.mp he
  rw [jump,← add_assoc] at h
  have hh : ((s + tick K i) i).val ≤ c := by
    have ht := h i
    rw [mono_tick he.2] at ht
    omega
  rw [amplitude,norm_mul]
  exact (mul_le_mul (hr i hh) (hr j (h j)) (norm_nonneg _) (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

end FCI.Bose.Cap
