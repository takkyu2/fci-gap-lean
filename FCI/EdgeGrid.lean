module

public import FCI.EdgeLine

/-!
# Extending a local level separation across the mesh
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box.Mesh

structure Grid (k : ℕ) [NeZero k] (ε : ℝ) where
  val : Cell k k → Levels
  X : Cell k k → M₃
  Y : Cell k k → M₃
  ω : ℂ
  norm : ‖ω‖ = 1
  flux : ω ^ (k*k) = cubeRoot
  order : ∀ p, Antitone (val p)
  east : ∀ p, Edge (val p) (val (p+(1,0))) (X p) ε
  north : ∀ p, Edge (val p) (val (p+(0,1))) (Y p) ε
  faces : ∀ p, X (p+(0,1)) * Y p = ω • (Y (p+(1,0)) * X p)

variable {k : ℕ} [NeZero k] {ε : ℝ}

theorem walk (f : Cell k k → ℝ) (a b : Cell k k) (h : ∀ z, |f (z+b)-f z| ≤ ε) (n : ℕ) :
    |f (a+n • b)-f a| ≤ n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*ε)]
    exact (abs_sub_le _ (f (a+n • b)) _).trans (add_le_add (h _) ih)

open scoped Fin.CommRing in
theorem coordinate (p : Cell k k) :
    p.1.val • ((1,0) : Cell k k) + p.2.val • ((0,1) : Cell k k) = p := by
  apply Prod.ext <;> simp [nsmul_eq_mul]

theorem Grid.travel (g : Grid k ε) (he : 0 < ε) (p : Cell k k) (i : Fin 3) :
    |g.val p i-g.val 0 i| ≤ 4096*k*ε := by
  let f := fun x => g.val x i
  have hx := walk f 0 (1,0) (fun z => (g.east z).spectrum (g.order _) (g.order _) i) p.1.val
  rw [zero_add] at hx
  have hy := walk f (p.1.val • ((1,0) : Cell k k)) (0,1)
    (fun z => (g.north z).spectrum (g.order _) (g.order _) i) p.2.val
  rw [coordinate p] at hy
  have hi : (p.1.val:ℝ) ≤ k := by exact_mod_cast p.1.isLt.le
  have hj : (p.2.val:ℝ) ≤ k := by exact_mod_cast p.2.isLt.le
  refine ((abs_sub_le _ _ _).trans (add_le_add hy hx)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hi he.le,mul_le_mul_of_nonneg_right hj he.le]

theorem Grid.compare (g : Grid k ε) (he : 0 < ε) {i j : Fin 3}
    (hg : 10000*k*ε ≤ |g.val 0 i-g.val 0 j|) (p q : Cell k k) :
    128*k*ε ≤ |g.val p i-g.val q j| := by
  have hx := g.travel he p i
  rw [abs_sub_comm] at hx
  linarith only [hx,g.travel he q j,hg,abs_sub_le (g.val 0 i) (g.val p i) (g.val 0 j),
    abs_sub_le (g.val p i) (g.val q j) (g.val 0 j),mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]

end FCI.Box.Mesh
