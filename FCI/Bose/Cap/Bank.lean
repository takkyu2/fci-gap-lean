module

public import FCI.Bose.Cap.Cross
public import FCI.Bose.Cap.Clip

/-!
# Volume-independent leakage for a finite detector family
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}
variable {σ : Type} [Fintype σ] {D : σ → Word ι → ℂ} {A : Ket ι K → Ket ι K}
    {T : ℝ} {d : σ → ι → Bool}

def Represents (D : σ → Word ι → ℂ) (A : Ket ι K → Ket ι K) :=
  ∀ v w, ip w (A v) = ∑ z, ip (detect K (D z) w) (detect K (D z) v)

def localLoad (D : σ → Word ι → ℂ) (i : ι) := ∑ z, size (D z)*loadAt (D z) i

def weightedLoad (c : ℕ) (D : σ → Word ι → ℂ) (d : σ → ι → Bool) (i : ι) :=
  ∑ z, size (D z)*loadAt (D z) i*radiusLoss c (d z i)

structure Light (T : ℝ) (c : ℕ) (D : σ → Word ι → ℂ) (d : σ → ι → Bool) : Prop where
  pos : 0 ≤ T
  full : ∀ i, localLoad D i ≤ T
  distant : ∀ i, weightedLoad c D d i ≤ 2*T

theorem Represents.exterior (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (hw : Outside c i w) : ip w (A v) ≤ localLoad D i*(‖w‖*loss a i v) := by
  rw [hr v w,localLoad,sum_mul]
  refine sum_le_sum fun z _ => ?_
  exact (Complex.re_le_norm _).trans (edge_detect h hv hw (D z))

theorem Represents.edge (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (he : Light T c D d) (i : ι) :
    ‖exceed c i (A v)‖ ≤ T*loss a i v := by
  have hh : 0 ≤ loss a i v := Real.sqrt_nonneg _
  have ht := he.pos
  obtain hg | hg := (norm_nonneg (exceed c i (A v))).eq_or_lt
  · rw [←hg]; positivity
  apply le_of_mul_le_mul_left _ hg
  have hu := hr.exterior h hv (outside_exceed c i (A v))
  rw [exceed_ip,sq] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right (he.full i) (by positivity)).trans_eq (by ring))

theorem Represents.spill (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (he : Light T c D d) :
    ‖A v‖^2 ≤ ‖clip c (A v)‖^2 + T^2*tax a * due a v := by
  refine (sum_exceed c (A v)).trans (add_le_add_right ?_ _)
  rw [due,mul_sum]
  refine sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hr.edge h hv he i) 2).trans_eq ?_
  rw [mul_pow,loss,Real.sq_sqrt (mul_nonneg (tax_nn a) (ledger_nn a i v)),mul_assoc]

end FCI.Bose.Cap
