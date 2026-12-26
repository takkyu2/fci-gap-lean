module

public import FCI.Bose.Cap.Bank

/-!
# Adding the anticommutators and reserving all distant pairs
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

def mixedPairs (a : ℝ) (D : σ → Word ι → ℂ) (d : σ → ι → Bool) (v : Ket ι K) :=
  ∑ i, ∑ z, retained a (d z i) i v (D z)

theorem Light.accrue (he : Light T c D d) (a : ℝ) (v : Ket ι K) (i : ι) :
    (∑ z, mixedCost a c (d z i) i v (D z)) ≤ 4*T*tax a*ledger a i v := by
  have ht := tax_nn a
  have hl := ledger_nn a i v
  calc
    _ = 2*weightedLoad c D d i*tax a*ledger a i v := by
      rw [weightedLoad,mul_sum,sum_mul,sum_mul]
      exact sum_congr rfl fun z _ => by unfold mixedCost; ring
    _ ≤ 2*(2*T)*tax a*ledger a i v := by gcongr; exact he.distant i
    _ = _ := by ring

omit [DecidableEq ι] in
theorem Limited.marked (hv : Limited c v) (i : ι) (g : ℕ → ℝ) :
    Limited c (mark K i g v) := by
  intro s hs
  exact hv _ (fun he => by rw [mark_at,he,mul_zero] at hs; contradiction)

theorem Represents.mixed (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (he : Light T c D d) :
    mixedPairs a D d v ≤ 2*ip (clip c (A v)) (deterrent K a v) + 4*T*tax a*due a v := by
  rw [mixedPairs,deterrent,LinearMap.sum_apply,ip_sum',due,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [ip_swap,ip,(hv.marked i (penalty a)).inner_clip,←ip,hr v,mul_sum]
  refine le_trans ?_ (add_le_add_right (he.accrue a v i) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [ip_swap]
  exact cross h hv (d z i) i (D z)

def totalError (T : ℝ) := T^2+4*T

theorem Represents.saved (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (he : Light T c D d) :
    ‖A v‖^2 + mixedPairs a D d v + ‖deterrent K a v‖^2 ≤
      ‖clip c (A v) + deterrent K a v‖^2 + totalError T*tax a*due a v := by
  rw [norm_add_sq (𝕜:=ℂ)]
  unfold totalError
  have hm := hr.mixed h hv he
  change _ ≤ ‖clip c (A v)‖^2 + 2 * ip (clip c (A v)) (deterrent K a v) + _ + _
  linarith only [hm,hr.spill h hv he]

end FCI.Bose.Cap
