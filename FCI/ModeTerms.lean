module

public import FCI.RadialTerms

/-!
# Expanding the detector rows in physical site operators
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Screen Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {P : Envelope}
    {f : Orb (Cell L H) → ℂ} {fs : Word L H}

theorem mode_weight (hf : Rooted (2*P.r) P.C x f) :
    (∑ i, ‖f i‖ * exp (P.r*sep x i.1)) ≤ P.M := by
  let g := fun i => (exp (P.r*sep x i.1):ℂ) * f i
  have he (i) : ‖g i‖ = ‖f i‖ * exp (P.r*sep x i.1) := by
    rw [show g i = _ * f i from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),mul_comm]
  have hg : Rooted P.r P.C x g := by
    intro i
    rw [he]
    refine (mul_le_mul_of_nonneg_right (hf i) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,decay,decay,← exp_add]
    ring_nf
  simpa only [he,Envelope.M] using! (hg.sum P.pos P.Cpos.le).trans (le_add_of_nonneg_left zero_le_one)

theorem ann_bound {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : ‖boundedOp (ann i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  exact ann_contract i w

def mode_terms (hf : Rooted (2*P.r) P.C x f) :
    RadialTerms x P.r 1 P.M (boundedOp (mode f)) where
  I := Orb (Cell L H)
  finite := inferInstance
  op i := f i • boundedOp (ann i)
  ρ i := sep x i.1
  nn i := sep_nn _ _
  supported i := Supported.smul (show Supported (sites (inside x (sep x i.1))) 1 (boundedOp (ann i)) from
    Body.lower (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,mem_univ _⟩)) _
  total := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact (mode_apply f v).symm
  cost := by
    refine le_trans ?_ (mode_weight hf)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ann_bound i)

def word_terms (P : Envelope) (x : Cell L H) (fs : Word L H)
    (hf : ∀ f ∈ fs, Rooted (2*P.r) P.C x f) :
    RadialTerms x P.r (fs.length:ℤ) (P.M^fs.length) (boundedOp (word fs)) := by
  induction fs with
  | nil =>
    have hi : ‖(1:EndC L H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [one_mul,one_apply_eq_self])
    simpa only [List.length_nil,Nat.cast_zero,pow_zero,mul_zero,exp_zero,mul_one] using!
      RadialTerms.single x P.r (R := 0) le_rfl (Supported.one _) hi
  | cons f fs ih =>
    rw [List.length_cons,Nat.cast_succ,add_comm (fs.length:ℤ),pow_succ']
    exact (mode_terms (hf f (List.mem_cons_self ..))).product
      (ih fun g hg => hf g (List.mem_cons_of_mem _ hg))

end FCI.Box
