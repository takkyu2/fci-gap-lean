module

public import FCI.WordNorm

/-!
# Near-commutation of the unsuccessful outcome and a distant observable

The mixed CAR terms all act on the already detected vector Dv.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M d : ℝ} {fs ds : List (ι → ℂ)} {f : ι → ℂ}

def gradedError (f : ι → ℂ) (ds : List (ι → ℂ)) (w : State ι) :=
  mode f (LinearMap.adjoint (word ds) w) -
    (-1:ℂ)^ds.length • LinearMap.adjoint (word ds) (mode f w)

theorem graded_cons (g : ι → ℂ) (w : State ι) :
    gradedError f (g::ds) w =
      gradedError f ds (LinearMap.adjoint (mode g) w) +
      (-1:ℂ)^ds.length • LinearMap.adjoint (word ds) (overlap f g • w) := by
  rw [gradedError,gradedError,word,LinearMap.adjoint_comp,LinearMap.comp_apply,
    LinearMap.comp_apply,cross f g,map_sub,smul_sub,List.length_cons,pow_succ',mul_smul,
    neg_one_smul]
  abel

theorem graded_bound (hm : 1 ≤ M) (hd : 0 ≤ d) (h : boundedRows M ds)
    (hc : ∀ g ∈ ds, ‖overlap f g‖ ≤ d) (w : State ι) :
    ‖gradedError f ds w‖ ≤ (ds.length:ℝ) * M^ds.length * d * ‖w‖ := by
  have hp := zero_le_one.trans hm
  induction ds generalizing w with
  | nil => simp [gradedError,word]
  | cons g gs ih =>
    rw [graded_cons]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    have h₁ := (ih h.tail (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (LinearMap.adjoint (mode g) w)).trans
        (mul_le_mul_of_nonneg_left (l1_adj h.head _) (by positivity))
    have h₂ := h.tail.adj hp (overlap f g • w)
    rw [norm_smul] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hc g (by simp)) (norm_nonneg _)) (pow_nonneg hp _))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ M^gs.length * d * ‖w‖)]

theorem word_mode (f : ι → ℂ) (gs : List (ι → ℂ)) (v : State ι) :
    word gs (mode f v) = (-1:ℂ)^gs.length • mode f (word gs v) := by
  rw [mode_word,← mul_smul,← mul_pow]
  simp

theorem miss_error (c : ℝ) (v : State ι) :
    mode f (miss (word ds) c v) - miss (word ds) c (mode f v) =
    -(c:ℂ) • gradedError f ds (word ds v) := by
  rw [miss_at,miss_at,map_sub,map_smul,word_mode f, map_smul,gradedError,
    neg_smul,smul_sub]
  abel

end FCI.Fock
