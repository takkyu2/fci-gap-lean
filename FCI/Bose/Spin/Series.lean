module

public import FCI.Bose.Spin.Supported
public import FCI.MeanRegion

/-!
# Spin observables. Finite sums of homogeneous terms at a given spatial scale
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

inductive Series (d : Scale L H r V) (x : Cell L H) : ℝ → EndC L H → Prop
  | atom {R : ℝ} {A : EndC L H} (hr : 0 ≤ R)
      (ha : Supported (sites (d.region x R)) 0 A) : Series d x (‖A‖ * exp (4*r*R)) A
  | plus {M N : ℝ} {A B : EndC L H} (ha : Series d x M A) (hb : Series d x N B) :
      Series d x (M+N) (A+B)
  | mono {M N : ℝ} {A : EndC L H} (ha : Series d x M A) (he : M ≤ N) : Series d x N A

def away (S : Finset (Cell L H)) := Supported.space (sites Sᶜ) 0

theorem away_of_disjoint (ha : Supported (sites S) 0 A) (he : Disjoint S T) :
    A ∈ away T := ha.mono (sites_mono (fun _ hi => mem_compl.mpr (disjoint_left.mp he hi)))

namespace Series

theorem zero (d : Scale L H r V) (x : Cell L H) : Series d x 0 0 := by
  simpa only [norm_zero,zero_mul] using
    atom (d := d) (x := x) (R := 0) le_rfl (Supported.zero _ _)

theorem sum {I : Type*} {s : Finset I} {F : I → EndC L H} {m : I → ℝ}
    (h : ∀ i ∈ s, Series d x (m i) (F i)) : Series d x (∑ i ∈ s, m i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero ..
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem norm (h : Series d x M A) : ‖A‖ ≤ M := by
  induction h with
  | atom hr => exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (by norm_num) d.rate.le) hr))
  | plus _ _ hi hj => exact (norm_add_le ..).trans (add_le_add hi hj)
  | mono _ he hi => exact hi.trans he

theorem nn (h : Series d x M A) : 0 ≤ M := (norm_nonneg _).trans h.norm

theorem smul (h : Series d x M A) (z : ℂ) : Series d x (‖z‖*M) (z • A) := by
  induction h with
  | atom hr ha =>
    have he := atom (d := d) (x := x) hr (ha.smul z)
    rwa [norm_smul,mul_assoc] at he
  | plus _ _ hi hj => rw [mul_add,smul_add]; exact hi.plus hj
  | mono _ he hi => exact hi.mono (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem neg (h : Series d x M A) : Series d x M (-A) := by
  have he := h.smul (-1)
  rw [norm_neg,norm_one,one_mul,show (-1:ℂ) • A = -A from neg_one_smul ℂ A] at he
  exact he

theorem bound (h : Series d x M A) (S : Finset (Cell L H)) (hs : S.Nonempty) :
    error (away S) A ≤ M*d.mass x S := by
  have hp := (d.mass_pos x hs).le
  induction h with
  | @atom R A hr ha =>
    by_cases he : Disjoint (d.region x R) S
    · rw [error,infDist_zero_of_mem (show A ∈ (away S : Set _) from away_of_disjoint ha he)]
      exact mul_nonneg (by positivity) hp
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp he
    rw [mul_assoc,error_quotient]
    exact (Submodule.Quotient.norm_mk_le _ _).trans
      (le_mul_of_one_le_right (norm_nonneg _) (d.meets hz hy))
  | plus _ _ hi hj =>
    rw [add_mul,error_quotient,map_add]
    rw [error_quotient] at hi hj
    exact (norm_add_le ..).trans (add_le_add hi hj)
  | mono _ he hi => exact hi.trans (mul_le_mul_of_nonneg_right he hp)

end Series

end FCI.Bose.Spin
