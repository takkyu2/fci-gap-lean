module

public import FCI.SignedControl

/-!
# Physical loss on one orbital, tested on arbitrary annihilation words

The removed-particle outcome has a fermionic sign depending on the
length of the measured word. Only its squared norm is used.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Fock

variable {ι : Type} [DecidableEq ι]

def fade (d : ι → ℝ) (f : ι → ℂ) (i : ι) := (d i : ℂ) * f i
def faded (d : ι → ℝ) (fs : List (ι → ℂ)) := fs.map (fade d)
def oneLoss (i : ι) (t : ℝ) (j : ι) := if i = j then t else 1

variable [Fintype ι]

def stay (i : ι) (t : ℝ) : Op ι :=
  LinearMap.id + ((t:ℂ)-1) • occ i

theorem stay_at (i : ι) (t : ℝ) (v : State ι) (s : Finset ι) :
    stay i t v s = if i ∈ s then (t:ℂ) * v s else v s := by
  by_cases h : i ∈ s <;> simp [stay,occ_at,h]; ring

theorem stay_norm (i : ι) (t : ℝ) (v : State ι) :
    ‖stay i t v‖^2 + (1-t^2) * ‖ann i v‖^2 = ‖v‖^2 := by
  rw [← part_eq,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : i ∈ s <;>
    simp [part,stay_at,h,mul_pow,Complex.norm_real,Real.norm_eq_abs]; ring

theorem ann_stay (i j : ι) (t : ℝ) (v : State ι) :
    ann j (stay i t v) = (oneLoss i t j:ℂ) • stay i t (ann j v) := by
  apply PiLp.ext
  intro s
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [ann_at,stay_at,hi,oneLoss]; ring
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [ann_at,stay_at,hi,hj,oneLoss,hij]; ring

theorem mode_stay (i : ι) (t : ℝ) (f : ι → ℂ) (v : State ι) :
    mode f (stay i t v) = stay i t (mode (fade (oneLoss i t) f) v) := by
  simp only [mode_apply,ann_stay,fade,map_sum,map_smul,mul_smul,smul_comm (f _) (↑(oneLoss _ _ _):ℂ)]

theorem word_stay (i : ι) (t : ℝ) (fs : List (ι → ℂ)) (v : State ι) :
    word fs (stay i t v) = stay i t (word (faded (oneLoss i t) fs) v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [word,LinearMap.comp_apply,ih,mode_stay]
    rfl

theorem removed_mode (i : ι) (t : ℝ) (f : ι → ℂ) (v : State ι) :
    mode (fade (oneLoss i t) f) (ann i v) = mode f (ann i v) := by
  have he : ann i (ann i v) = 0 := by
    ext s
    by_cases hi : i ∈ s <;> simp [ann_at,hi]
  rw [mode_apply,mode_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : i = j
  · subst j; rw [he,smul_zero,smul_zero]
  · simp [fade,oneLoss,hj]

theorem removed_word (i : ι) (t : ℝ) (fs : List (ι → ℂ)) (v : State ι) :
    ann i (word (faded (oneLoss i t) fs) v) =
      (-1:ℂ)^fs.length • word fs (ann i v) := by
  induction fs with
  | nil => simp [faded,word]
  | cons f fs ih =>
    rw [show faded (oneLoss i t) (f::fs) = fade (oneLoss i t) f::faded (oneLoss i t) fs from rfl,
      word,word,LinearMap.comp_apply,LinearMap.comp_apply,ann_mode,ih,map_smul,List.length_cons,
      pow_succ',mul_smul,neg_one_smul]
    have hu : mode (fade (oneLoss i t) f) (ann i (word (faded (oneLoss i t) fs) v)) =
        mode f (ann i (word (faded (oneLoss i t) fs) v)) := removed_mode ..
    rw [ih,map_smul,map_smul] at hu
    rw [hu]

def leak (i : ι) (t : ℝ) (v : State ι) (j : Bool) :=
  if j then stay i t v else (√(1-t^2):ℂ) • ann i v

theorem leak_word (i : ι) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (fs : List (ι → ℂ)) (v : State ι) :
    ∑ j, ‖word fs (leak i t v j)‖^2 = ‖word (faded (oneLoss i t) fs) v‖^2 := by
  have he := stay_norm i t (word (faded (oneLoss i t) fs) v)
  rw [removed_word,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at he
  have hn : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  simpa only [Fintype.sum_bool,leak,Bool.false_eq_true,ite_false,ite_true,word_stay,
    map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt hn] using he

end FCI.Fock
