module

public import FCI.Swap

/-!
# Applying local words before and after the exchange
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Finset ι} {i : ι}

theorem swap_out (hi : i ∉ B) (t : Finset ι) (v g : State ι) :
    ann i (swap B 0 t v g) = swap B 0 t (ann i v) g := by
  apply PiLp.ext
  intro s
  have hm : i ∈ recombine B s t ↔ i ∈ s := by simp [recombine,hi]
  by_cases hs : i ∈ s
  · simp [ann_at,swap_at,hm,hs]
  have h₁ : recombine B (insert i s) t = insert i (recombine B s t) := by
    ext; simp [recombine]; grind
  have h₂ : recombine B t (insert i s) = recombine B t s := by ext; simp [recombine]; grind
  simp only [ann_at,hm,ite_eq_right hs,swap_at,h₁,h₂,pow_zero,one_mul]
  linear_combination v (insert i (recombine B s t)) * g (recombine B t s) * crossing_out hs hi t

theorem swap_in (hi : i ∈ B) (k : ℕ) (t : Finset ι) (v g : State ι) :
    ann i (swap B k t v g) = swap B (k+1) t v (ann i g) := by
  apply PiLp.ext
  intro s
  have hm : i ∈ recombine B t s ↔ i ∈ s := by simp [recombine,hi]
  by_cases hs : i ∈ s
  · simp [ann_at,swap_at,hm,hs]
  have h₁ : recombine B (insert i s) t = recombine B s t := by ext; simp [recombine]; grind
  have h₂ : recombine B t (insert i s) = insert i (recombine B t s) := by
    ext; simp [recombine]; grind
  have hp : parityAt B (insert i s) t = parityAt B s t := by
    rw [parityAt,parityAt,show insert i s \ B = s \ B by ext; simp; grind]
  simp only [ann_at,hm,ite_eq_right hs,swap_at,h₁,h₂,hp,pow_succ]
  linear_combination parityAt B s t^k * v (recombine B s t) *
    g (insert i (recombine B t s)) * crossing_in hs hi t

theorem swap_mode_out {f : ι → ℂ} (hf : ∀ i ∈ B, f i = 0) (t : Finset ι) (v g : State ι) :
    mode f (swap B 0 t v g) = swap B 0 t (mode f v) g := by
  rw [mode_apply,mode_apply,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply]
  by_cases hi : i ∈ B
  · rw [hf _ hi,zero_smul,zero_smul]
  · rw [swap_out hi]

theorem swap_mode_in {f : ι → ℂ} (hf : ∀ i ∉ B, f i = 0)
    (k : ℕ) (t : Finset ι) (v g : State ι) :
    mode f (swap B k t v g) = swap B (k+1) t v (mode f g) := by
  rw [mode_apply,mode_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : i ∈ B
  · rw [swap_in hi]
  · rw [hf _ hi,zero_smul,zero_smul]

theorem swap_word_out {fs : List (ι → ℂ)} (hf : ∀ f ∈ fs, ∀ i ∈ B, f i = 0)
    (t : Finset ι) (v g : State ι) :
    word fs (swap B 0 t v g) = swap B 0 t (word fs v) g := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [word,LinearMap.comp_apply,ih (fun h hh => hf h (List.mem_cons_of_mem _ hh)),
      swap_mode_out (hf f (by simp))]
    rfl

theorem swap_word_in {fs : List (ι → ℂ)} (hf : ∀ f ∈ fs, ∀ i ∉ B, f i = 0)
    (t : Finset ι) (v g : State ι) :
    word fs (swap B 0 t v g) = swap B fs.length t v (word fs g) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [word,LinearMap.comp_apply,ih (fun h hh => hf h (List.mem_cons_of_mem _ hh)),
      swap_mode_in (hf f (by simp))]
    rfl

end FCI.Fock
