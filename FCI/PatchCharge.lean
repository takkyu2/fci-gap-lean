module

public import FCI.NumberWord

/-!
# Exact charge gain of a detected replacement
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : State ι} {τ c : ℝ}
    {L : Op ι} {fs : List (ι → ℂ)}

theorem partition_count (B : Finset ι) (v : State ι) :
    countIn B v + countIn Bᶜ v = countIn univ v :=
  sum_add_sum_compl _ _

theorem count_swap (B : Finset ι) (v g : State ι) :
    ∑ t, countIn univ (swap B 0 t v g) =
      ‖v‖^2 * countIn B g + countIn Bᶜ v * ‖g‖^2 := by
  simp_rw [← partition_count B (swap B 0 _ _ _)]
  rw [sum_add_distrib]
  congr 1
  · unfold countIn
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [swap_in hi,swap_norm]
  · unfold countIn
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [swap_out (mem_compl.mp hi),swap_norm]

/-- The second-copy configuration labels the Kraus outcomes of the exchange. -/
def changePatch (L : Op ι) (c τ : ℝ) (B : Finset ι) (g v : State ι) :
    Option (Finset ι) → State ι
  | none => miss L c v
  | some t => (√τ : ℂ) • swap B 0 t (L v) g

def Quad (F : State ι → ℝ) : Prop :=
  ∀ (a : ℂ) v, F (a • v) = ‖a‖^2 * F v

theorem change_apply (ht : 0 ≤ τ) (B : Finset ι) (v g : State ι)
    {F : State ι → ℝ} (hF : Quad F) :
    ∑ i, F (changePatch L c τ B g v i) =
      F (miss L c v) + τ * ∑ t, F (swap B 0 t (L v) g) := by
  rw [Fintype.sum_option]
  simp only [changePatch,hF _ _,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt ht,mul_sum]

theorem CompleteTest.patch_norm (h : CompleteTest L c τ) (ht : 0 ≤ τ)
    (B : Finset ι) (hg : ‖g‖ = 1) (v : State ι) :
    ∑ i, ‖changePatch L c τ B g v i‖^2 = ‖v‖^2 := by
  have hq : Quad (fun x : State ι => ‖x‖^2) := fun _ _ => by simp only [norm_smul,mul_pow]
  rw [change_apply ht B v g hq,swap_norm,hg,one_pow,mul_one,h v]

theorem CompleteTest.patch_count (h : CompleteTest (word fs) c τ) (ht : 0 ≤ τ)
    (B : Finset ι) (hg : ‖g‖ = 1) (v : State ι) :
    ∑ i, countIn univ (changePatch (word fs) c τ B g v i) =
      countIn univ v + τ * ((countIn B g - fs.length) * ‖word fs v‖^2 - countIn B (word fs v)) := by
  have hq : Quad (countIn (univ : Finset ι)) := by
    intro a x
    simp only [countIn,map_smul,norm_smul,mul_pow,mul_sum]
  rw [change_apply ht B v g hq,count_swap,hg,one_pow,mul_one]
  linear_combination h.charge_loss v + τ * partition_count B (word fs v)

theorem CompleteTest.patch_deficit (h : CompleteTest (word fs) c τ) (ht : 0 ≤ τ)
    (B : Finset ι) (hg : ‖g‖ = 1) (v : State ι) (N : ℕ) :
    (∑ i, (deficit N (changePatch (word fs) c τ B g v i) -
      surplus N (changePatch (word fs) c τ B g v i))) =
      (deficit N v - surplus N v) -
        τ * ((countIn B g - fs.length) * ‖word fs v‖^2 - countIn B (word fs v)) := by
  simp only [signed_eq,sum_sub_distrib,← mul_sum,h.patch_norm ht B hg,h.patch_count ht B hg]
  ring

end FCI.Fock
