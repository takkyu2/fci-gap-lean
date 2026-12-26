module

public import FCI.Bose.Loss.Bank

/-!
# Composing local loss at any finite set of sites
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}

def blank (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) (f : ι → ℝ) :
    Bank K ∅ f where
  I := Unit
  finite := inferInstance
  op := fun _ => LinearMap.id
  degree := fun _ => 0
  grade := by simp
  body := fun _ => Body.one
  card := by simp
  law := by simp
  pass := by simp [scale]
  cost := by simp
  reset := by simp

theorem erase_ne (hne : j ≠ i) (a b : ℝ) (l : Digit K) (v : Ket ι K) :
    mark K j (gate b) (valve i a l v) = valve i a l (mark K j (gate b) v) := by
  apply PiLp.ext
  intro s
  rw [mark_at,valve,shift_at,shift_at,mark_at,step_ne s l hne,mul_left_comm]

def Bank.insert (p : Bank K S f) (hi : i ∉ S) (hf : f i ∈ Set.Icc (0:ℝ) 1) :
    Bank K (insert i S) f where
  I := p.I × Digit K
  finite := inferInstance
  op u := (valve i (f i) u.2).comp (p.op u.1)
  degree u := u.2.val + p.degree u.1
  grade u := by
    rw [card_insert_of_notMem hi,mul_add,mul_one,add_comm]
    exact Nat.add_le_add (p.grade _) (Nat.le_of_lt_succ u.2.isLt)
  body u := by
    rw [Nat.cast_add]
    exact (valve_body (mem_insert_self i S) _ u.2).comp
      ((p.body u.1).mono (subset_insert ..))
  card := by
    rw [Fintype.card_prod,Fintype.card_fin,card_insert_of_notMem hi,pow_succ]
    exact Nat.mul_le_mul_right _ p.card
  law v := by
    rw [Fintype.sum_prod_type]
    simp only [LinearMap.comp_apply,valve_total hf,p.law]
  pass u j v := by
    simp only [LinearMap.comp_apply,one_down hf,p.pass,map_smul,smul_smul]
    by_cases he : j = i
    · subst j; simp [scale,hi]
    simp [scale,he]
  cost j b v := by
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (p.cost j b v)
    refine sum_le_sum fun u _ => ?_
    exact (sum_le_sum fun l _ => valve_cost hf i j l (p.op u v) b).trans_eq (valve_total hf i _)
  reset u j hj he b v := by
    rw [LinearMap.comp_apply]
    by_cases hn : j = i
    · subst j; rw [he,valve_empty]
    rw [erase_ne hn,p.reset _ _ ((mem_insert.mp hj).resolve_left hn) he,map_zero]

theorem bank_exists (K : ℕ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι) :
    Nonempty (Bank K S f) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨blank ι K f⟩
  | @insert i S hi ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.insert hi (hf i)⟩

end FCI.Bose.Loss
