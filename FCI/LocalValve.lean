module

public import FCI.GradedComm
public import FCI.DiagonalLoss

/-!
# Exact diagonal loss using only the attenuated orbitals
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def leakOp (i : ι) (t : ℝ) (j : Bool) : Op ι :=
  if j then stay i t else (√(1-t^2):ℂ) • ann i

theorem leak_apply (i : ι) (t : ℝ) (j : Bool) (v : State ι) :
    leakOp i t j v = leak i t v j := by cases j <;> rfl

theorem leak_body {s : Finset ι} {i : ι} (hi : i ∈ s) (t : ℝ) (j : Bool) :
    Body s (if j then 0 else 1) (leakOp i t j) := by
  cases j
  · exact .smul _ (.lower hi)
  · exact .add .one (.smul _ (.occupation hi))

structure Valves (s : Finset ι) (d : ι → ℝ) where
  J : Type
  finite : Fintype J
  op : J → Op ι
  grade : J → ℤ
  card : Fintype.card J = 2^s.card
  body : ∀ j, Body s (grade j) (op j)
  nonneg : ∀ j, 0 ≤ grade j
  loss : Loss (valve s d) (fun v j => op j v)

attribute [instance] Valves.finite

theorem valves (d : ι → ℝ) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    Nonempty (Valves s d) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => LinearMap.id,fun _ => 0,by simp,
      fun _ => .one,fun _ => le_rfl,fun fs v => ?_⟩
    have he : fade (valve ∅ d) = id := by funext f i; simp [valve,fade]
    simp [faded,he]
  | @insert i s hi ih =>
    obtain ⟨p⟩ := ih
    refine ⟨p.J × Bool,inferInstance,fun j => (leakOp i (d i) j.2).comp (p.op j.1),
      fun j => (if j.2 then 0 else 1) + p.grade j.1,?_,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,p.card,card_insert_of_notMem hi,pow_succ]
    · exact fun j => (leak_body (mem_insert_self ..) _ j.2).comp
        ((p.body _).mono (subset_insert ..))
    · exact fun j => add_nonneg (by split <;> decide) (p.nonneg _)
    · intro fs v
      rw [Fintype.sum_prod_type]
      simp only [LinearMap.comp_apply,leak_apply,leak_word i (hd i),p.loss _ _,valve_insert hi]

theorem Valves.contract {s : Finset ι} {d : ι → ℝ} (p : Valves s d)
    (j : p.J) (v : State ι) : ‖p.op j v‖ ≤ ‖v‖ := by
  have hh := single_le_sum (s := univ) (f := fun k => ‖p.op k v‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  exact le_of_sq_le_sq (hh.trans_eq (p.loss.norm v)) (norm_nonneg _)

end FCI.Fock
