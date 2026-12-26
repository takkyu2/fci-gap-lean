module

public import FCI.Bose.Canonical.Occupation

/-!
# Local functions of canonical occupation and exact discrete differences
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}

def mark (K : ℕ) (i : ι) (g : ℕ → ℝ) : Act ι K where
  toFun v := WithLp.toLp 2 (fun s => (g (s i).val:ℂ) * v s)
  map_add' v w := by apply PiLp.ext; intro s; simp [mul_add]
  map_smul' a v := by apply PiLp.ext; intro s; simp [mul_left_comm]

omit [DecidableEq ι] in
theorem mark_at (i : ι) (g : ℕ → ℝ) (v : Ket ι K) (s : Config ι K) :
    mark K i g v s = (g (s i).val:ℂ) * v s := rfl

theorem mark_symm (i : ι) (g : ℕ → ℝ) : (mark K i g).IsSymmetric := by
  intro v w
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact sum_congr rfl fun s _ => by
    rw [mark_at,mark_at,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem marked (i : ι) (g : ℕ → ℝ) (v : Ket ι K) :
    ip v (mark K i g v) = ∑ s, g (s i).val * ‖v s‖^2 := by
  rw [ip,PiLp.inner_apply,Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mark_at,← smul_eq_mul,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (ip_self _)

theorem marked_sq (i : ι) (g : ℕ → ℝ) (v : Ket ι K) :
    ‖mark K i g v‖^2 = ∑ s, (g (s i).val)^2 * ‖v s‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun s _ => by rw [mark_at,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def diff (g : ℕ → ℝ) (n : ℕ) := g n - g (n-1)

theorem step (i : ι) (g : ℕ → ℝ) (v : Ket ι K) :
    down K i (mark K i g v) = mark K i g (down K i v) + down K i (mark K i (diff g) v) := by
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply,down_at,mark_at,mark_at,down_at,down_at,mark_at]
  by_cases h : s i = Fin.last K
  · have he : rootN (s+tick K i) i = 0 := by simp [rootN,tick,h]
    rw [he,zero_mul,zero_mul,zero_mul,mul_zero,add_zero]
  simp only [diff,Pi.add_apply,tick,Pi.single_eq_same,Fin.val_add_one,h,ite_false,
    Nat.add_sub_cancel,Complex.ofReal_sub]
  ring

theorem other (h : j ≠ i) (g : ℕ → ℝ) (v : Ket ι K) :
    down K j (mark K i g v) = mark K i g (down K j v) := by
  apply PiLp.ext
  intro s
  rw [down_at,mark_at,mark_at,down_at]
  simp only [tick,Pi.add_apply,Pi.single_eq_of_ne h.symm,add_zero]
  ring

theorem mode_mark (f : ι → ℂ) (i : ι) (g : ℕ → ℝ) (v : Ket ι K) :
    mode K f (mark K i g v) =
      mark K i g (mode K f v) + f i • down K i (mark K i (diff g) v) := by
  rw [mode_apply,mode_apply,map_sum,← sub_eq_iff_eq_add',← sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [step,smul_add,map_smul,add_sub_cancel_left]
  · intro j _ hj
    rw [other hj,map_smul,sub_self]
  simp

end FCI.Bose.Cap
