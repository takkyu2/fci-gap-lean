module

public import FCI.Bose.Cap.Detector

/-!
# Exact anticommutator expansion with a variable order for the two hits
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

theorem correction_eq (a : ℝ) (far : Bool) (i : ι) (v : Ket ι K) (p q : Word ι) :
    correction a far i v p q =
      ⟪lowerWord K p v,lowerWord K q (mark K i (penalty a) v)⟫_ℂ +
      ⟪lowerWord K p (mark K i (penalty a) v),lowerWord K q v⟫_ℂ - 2*
      (if far then ⟪mark K i (gate a) (lowerWord K p v),mark K i (gate a) (lowerWord K q v)⟫_ℂ
       else ⟪lowerWord K p (mark K i (gate a) v),lowerWord K q (mark K i (gate a) v)⟫_ℂ) := by
  cases far <;> simp only [correction,Bool.false_eq_true,ite_false,ite_true,PiLp.inner_apply,
    mul_sum,← sum_add_distrib,← sum_sub_distrib] <;>
    refine sum_congr rfl fun s _ => ?_ <;>
    simp only [mark_at,lower_at,delta,jumpDiff,Bool.false_eq_true,ite_false,ite_true,penalty,
      RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_ofNat,map_mul,map_pow] <;> ring

def hit (a : ℝ) (far : Bool) (i : ι) (v : Ket ι K) (X : Word ι → ℂ) :=
  if far then mark K i (gate a) (detect K X v) else detect K X (mark K i (gate a) v)

theorem form_eq (a : ℝ) (far : Bool) (i : ι) (v : Ket ι K) (X : Word ι → ℂ) :
    form X (correction a far i v) =
      ⟪detect K X v,detect K X (mark K i (penalty a) v)⟫_ℂ +
      ⟪detect K X (mark K i (penalty a) v),detect K X v⟫_ℂ -
      2*⟪hit a far i v X,hit a far i v X⟫_ℂ := by
  cases far <;> simp only [hit,Bool.false_eq_true,ite_false,ite_true,mark_form,detect_form,
    form,correction_eq,mul_sum,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_left_comm]

end FCI.Bose.Cap
