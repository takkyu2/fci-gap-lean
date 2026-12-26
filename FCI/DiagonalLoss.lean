module

public import FCI.SingleLoss

/-!
# Diagonal attenuation by finitely many physical losses
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : Type} [Fintype I]
    {d : ι → ℝ} {T : State ι → I → State ι}

def Loss (d : ι → ℝ) (T : State ι → I → State ι) : Prop :=
  ∀ fs v, ∑ i, ‖word fs (T v i)‖^2 = ‖word (faded d fs) v‖^2

def valve (s : Finset ι) (d : ι → ℝ) (i : ι) := if i ∈ s then d i else 1

omit [Fintype ι] in
theorem valve_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (d : ι → ℝ) (fs : List (ι → ℂ)) :
    faded (valve s d) (faded (oneLoss i (d i)) fs) = faded (valve (insert i s) d) fs := by
  have he : fade (valve s d) ∘ fade (oneLoss i (d i)) = fade (valve (insert i s) d) := by
    funext f j
    by_cases hj : i = j
    · subst j; simp [valve,fade,oneLoss,hi]
    · simp [valve,fade,oneLoss,hj,Ne.symm hj]
  simp only [faded,List.map_map,he]

theorem valve_loss (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    ∃ (J : Type) (_ : Fintype J) (T : State ι → J → State ι), Loss (valve s d) T := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun v _ => v,fun fs v => ?_⟩
    have he : fade (valve ∅ d) = id := by funext f i; simp [valve,fade]
    simp [faded,he]
  | @insert i s hi ih =>
    obtain ⟨J,hJ,T,ht⟩ := ih
    refine ⟨J × Bool,inferInstance,fun v j => leak i (d i) (T v j.1) j.2,fun fs v => ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [leak_word i (hd i),ht _ _,valve_insert hi]

theorem diagonal_loss (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) :
    ∃ (J : Type) (_ : Fintype J) (T : State ι → J → State ι), Loss d T := by
  have h : valve univ d = d := by ext; simp [valve]
  simpa only [h] using valve_loss hd univ

theorem Loss.norm (h : Loss d T) (v : State ι) : ∑ i, ‖T v i‖^2 = ‖v‖^2 := h [] v

theorem Loss.ann (h : Loss d T) (j : ι) (v : State ι) :
    ∑ i, ‖Fock.ann j (T v i)‖^2 = d j ^ 2 * ‖Fock.ann j v‖^2 := by
  let f : ι → ℂ := fun i => if j = i then 1 else 0
  have he : mode f = Fock.ann j := by simp [mode,f]
  have hf : mode (fade d f) = (d j : ℂ) • Fock.ann j := by simp [mode,fade,f]
  have ht := h [f] v
  simpa only [faded,List.map_cons,List.map_nil,word,LinearMap.comp_apply,LinearMap.id_apply,
    he,hf,LinearMap.smul_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using ht

theorem Loss.count (h : Loss d T) (v : State ι) :
    ∑ i, countIn univ (T v i) = ∑ j, d j ^ 2 * ‖Fock.ann j v‖^2 := by
  unfold countIn
  rw [sum_comm]
  exact sum_congr rfl fun j _ => h.ann j v

theorem Loss.charge (h : Loss d T) (hd : ∀ j, d j ∈ Set.Icc (0:ℝ) 1) (v : State ι) (N : ℕ) :
    ∑ i, (deficit N (T v i) - surplus N (T v i)) ≤
      deficit N v - surplus N v + (∑ j, (1-d j^2)) * ‖v‖^2 := by
  simp only [signed_eq,sum_sub_distrib,← mul_sum,h.norm v,h.count v]
  have ht (j : ι) : 0 ≤ 1-d j^2 := by nlinarith [(hd j).1,(hd j).2]
  have he := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ann_contract j v) 2) (ht j)
  rw [← sum_mul] at he
  simp only [sub_mul,one_mul,sum_sub_distrib] at he
  unfold countIn
  simp only [sub_mul]
  linarith only [he]

end FCI.Fock
