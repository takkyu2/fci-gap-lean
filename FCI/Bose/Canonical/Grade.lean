module

public import FCI.Bose.Canonical.Ladder

/-!
# Grading, sectors and unsaturated creation and annihilation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

def count (s : Config ι K) : ℕ := ∑ i, (s i).val

def slab (ι : Type*) [Fintype ι] (K n : ℕ) : Submodule ℂ (Ket ι K) where
  carrier := {v | ∀ s, n < count s → v s = 0}
  add_mem' := by
    intro a b ha hb s hs
    rw [PiLp.add_apply,ha s hs,hb s hs,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c v hv s hs
    rw [PiLp.smul_apply,hv s hs,smul_zero]

def Below (n : ℕ) (v : Ket ι K) := v ∈ slab ι K n

omit [DecidableEq ι] in
theorem count_le (s : Config ι K) (i : ι) : (s i).val ≤ count s :=
  Finset.single_le_sum (f := fun i => (s i).val) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [DecidableEq ι] in
theorem Below.mono {m : ℕ} (hv : Below n v) (h : n ≤ m) : Below m v :=
  fun s hs => hv s (h.trans_lt hs)

omit [DecidableEq ι] in
theorem Below.free (hv : Below n v) (hn : n < K) : Free v := by
  intro s i hi
  have h := count_le s i
  rw [hi,Fin.val_last] at h
  exact hv s (hn.trans_le h)

theorem count_step (h : rootN (s+tick K i) i ≠ 0) :
    count (s+tick K i) = count s + 1 := by
  have he : s i ≠ Fin.last K := by
    intro e
    simp [rootN,tick,e] at h
  have e : (∑ j, if j=i then (1:ℕ) else 0) = 1 := by simp
  conv_rhs => rhs; rw [← e]
  rw [count,count,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj,tick,Fin.val_add_one,he]
  · simp [hj,tick]

theorem count_prev (h : rootN s i ≠ 0) :
    count s = count (s-tick K i) + 1 := by
  simpa using (count_step (s := s-tick K i) (i := i) (by simpa using h))

theorem Below.down (hv : Below (n+1) v) (i : ι) :
    Below n (Canonical.down K i v) := by
  intro s hs
  rw [down_at]
  by_cases h : rootN (s+tick K i) i = 0
  · rw [h,zero_mul]
  rw [hv _ (by rw [count_step h]; omega),mul_zero]

theorem Below.lower (hv : Below n v) (i : ι) : Below n (Canonical.down K i v) :=
  (hv.mono (Nat.le_succ n)).down i

theorem Below.up (hv : Below n v) (i : ι) :
    Below (n+1) (Canonical.up K i v) := by
  intro s hs
  rw [up_at]
  by_cases h : rootN s i = 0
  · rw [h,zero_mul]
  rw [hv _ (by have := count_prev h; omega),mul_zero]

theorem adjoint_down (K : ℕ) (i : ι) : LinearMap.adjoint (down K i) = up K i := by
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [LinearMap.adjoint_inner_right,down_inner]

end FCI.Bose.Canonical
