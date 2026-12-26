module

public import FCI.Bose.Mode

/-!
# Canonical bosons with no truncation error on a prescribed finite sector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}

abbrev Config (ι : Type*) (K : ℕ) := ι → Fin (K+1)
abbrev Ket (ι : Type*) [Fintype ι] (K : ℕ) := EuclideanSpace ℂ (Config ι K)
abbrev Act (ι : Type*) [Fintype ι] (K : ℕ) := Module.End ℂ (Ket ι K)

def tick (K : ℕ) (i : ι) : Config ι K := Pi.single i 1

def rootN (s : Config ι K) (i : ι) : ℂ := (√((s i).val:ℝ):ℂ)

def down (K : ℕ) (i : ι) : Act ι K where
  toFun v := WithLp.toLp 2 (fun s => rootN (s+tick K i) i * v (s+tick K i))
  map_add' v w := by apply PiLp.ext; intro s; simp [mul_add]
  map_smul' a v := by apply PiLp.ext; intro s; simp [mul_left_comm]

def up (K : ℕ) (i : ι) : Act ι K where
  toFun v := WithLp.toLp 2 (fun s => rootN s i * v (s-tick K i))
  map_add' v w := by apply PiLp.ext; intro s; simp [mul_add]
  map_smul' a v := by apply PiLp.ext; intro s; simp [mul_left_comm]

theorem down_at (v : Ket ι K) (s : Config ι K) (i : ι) :
    down K i v s = rootN (s+tick K i) i * v (s+tick K i) := rfl

theorem up_at (v : Ket ι K) (s : Config ι K) (i : ι) :
    up K i v s = rootN s i * v (s-tick K i) := rfl

theorem down_inner (i : ι) (v w : Ket ι K) :
    ⟪down K i v,w⟫_ℂ = ⟪v,up K i w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Fintype.sum_equiv (Equiv.addRight (tick K i))
  intro s
  change ⟪down K i v s,w s⟫_ℂ = ⟪v (s+tick K i),up K i w (s+tick K i)⟫_ℂ
  rw [down_at,up_at,add_sub_cancel_right,← smul_eq_mul,← smul_eq_mul,
    inner_smul_left,inner_smul_right]
  simp only [rootN,Complex.conj_ofReal]

omit [Fintype ι] [DecidableEq ι] in
theorem rootN_sq (s : Config ι K) (i : ι) :
    rootN s i * rootN s i = ((s i).val:ℂ) := by
  rw [rootN,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

theorem up_down_at (v : Ket ι K) (s : Config ι K) (i : ι) :
    up K i (down K i v) s = ((s i).val:ℂ) * v s := by
  rw [up_at,down_at,sub_add_cancel,← mul_assoc,rootN_sq]

theorem down_down (v : Ket ι K) (i j : ι) :
    down K i (down K j v) = down K j (down K i v) := by
  by_cases h : i = j
  · rw [h]
  apply PiLp.ext
  intro s
  simp only [down_at,rootN,tick,
    Pi.add_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Ne.symm h),add_zero]
  rw [mul_left_comm,add_right_comm s]

def Free (v : Ket ι K) := ∀ s i, s i = Fin.last K → v s = 0

theorem commutator {v : Ket ι K} (hv : Free v) (i j : ι) :
    down K i (up K j v) = up K j (down K i v) + if i=j then v else 0 := by
  apply PiLp.ext
  intro s
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,down_at,up_at,add_sub_cancel_right,← mul_assoc,rootN_sq,
      PiLp.add_apply,up_down_at]
    by_cases hs : s i = Fin.last K
    · simp [hv s i hs]
    simp [tick,Fin.val_add_one,hs,add_mul]
  rw [ite_eq_right h,add_zero,down_at,up_at,up_at,down_at,
    sub_add_eq_add_sub s (tick K j) (tick K i)]
  simp only [rootN,tick,Pi.add_apply,Pi.sub_apply,Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne (Ne.symm h),add_zero,sub_zero]
  rw [mul_left_comm]

end FCI.Bose.Canonical
