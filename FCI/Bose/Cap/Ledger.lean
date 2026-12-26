module

public import FCI.Bose.Cap.Word

/-!
# Local budgets for the penalty and the jump across the cap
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

def slot (a : ℝ) (i : ι) (v : Ket ι K) (s : Config ι K) :=
  budget a (s i).val * ‖v s‖^2

def ledger (a : ℝ) (i : ι) (v : Ket ι K) := ∑ s, slot a i v s

def due (a : ℝ) (v : Ket ι K) := ∑ i, ledger a i v

def tolls (a : ℝ) (v : Ket ι K) := ∑ i, ‖mark K i (penalty a) v‖^2

def deterrent (K : ℕ) (a : ℝ) : Act ι K := ∑ i, mark K i (penalty a)

omit [DecidableEq ι] in
theorem slot_nn (a : ℝ) (i : ι) (v : Ket ι K) (s : Config ι K) :
    0 ≤ slot a i v s := mul_nonneg (budget_nn ..) (sq_nonneg _)

theorem ledger_nn (a : ℝ) (i : ι) (v : Ket ι K) : 0 ≤ ledger a i v :=
  sum_nonneg fun _ _ => slot_nn ..

theorem due_nn (a : ℝ) (v : Ket ι K) : 0 ≤ due a v := sum_nonneg fun _ _ => ledger_nn ..

theorem due_eq (a : ℝ) (v : Ket ι K) : due a v = crowd v + tolls a v := by
  rw [due,crowd,tolls,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    simp only [ledger,slot,budget,pair_cost,marked_sq,add_mul,sum_add_distrib]

theorem deterrent_ip (a : ℝ) (v : Ket ι K) :
    ip v (deterrent K a v) = ∑ i, ‖mark K i (gate a) v‖^2 := by
  rw [deterrent,LinearMap.sum_apply,ip_sum']
  exact sum_congr rfl fun i _ => by rw [marked,marked_sq]; rfl

theorem deterrent_le (ha : 2 ≤ a) (v : Ket ι K) :
    ip v (deterrent K a v) ≤ tax a * due a v := by
  rw [deterrent_ip,due,mul_sum]
  apply sum_le_sum
  intro i _
  rw [marked_sq,ledger,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [slot,← mul_assoc]
  have h := toll_self ha (s i).val
  exact mul_le_mul_of_nonneg_right
    (show penalty a (s i).val ≤ _ by linarith only [h,penalty_nn a (s i).val]) (sq_nonneg _)

theorem deterrent_symm (K : ℕ) (a : ℝ) : (deterrent (ι:=ι) K a).IsSymmetric := by
  intro v w
  simp only [deterrent,LinearMap.sum_apply,sum_inner,_root_.inner_sum]
  exact sum_congr rfl fun i _ => mark_symm i (penalty a) v w

theorem deterrent_sq (a : ℝ) (v : Ket ι K) :
    ‖deterrent K a v‖^2 = ∑ i, ∑ j, ‖mark K i (gate a) (mark K j (gate a) v)‖^2 := by
  rw [← ip_self,deterrent,LinearMap.sum_apply,ip_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_sum']
  refine sum_congr rfl fun j _ => ?_
  rw [ip,mark_symm,← ip_self,ip,mark_symm,mark_symm]
  congr 2
  apply PiLp.ext
  intro s
  simp only [mark_at,penalty,Complex.ofReal_pow]
  ring

end FCI.Bose.Cap
