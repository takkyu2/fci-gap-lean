module

public import FCI.ThreeGram
public import FCI.Cert.Three

/-!
# Transparent finite sums for the signed integer rows
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

variable {α E : Type*} [AddCommMonoid E]

def acc (l : List α) (f : α → E) : E := ∑ i : Fin l.length, f (l.get i)

theorem acc_nil (f : α → E) : acc [] f = 0 := by simp [acc]

theorem acc_cons (x : α) (l : List α) (f : α → E) :
    acc (x::l) f = f x + acc l f := by
  simp [acc,Fin.sum_univ_succ]

theorem acc_congr {l : List α} {f g : α → E} (h : ∀ a ∈ l, f a = g a) :
    acc l f = acc l g := sum_congr rfl fun i _ => h _ (l.get_mem i)

theorem acc_le {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    acc l f ≤ acc l g := sum_le_sum fun i _ => h _ (l.get_mem i)

theorem acc_nn {l : List α} {f : α → ℝ} (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ acc l f := sum_nonneg fun i _ => h _ (l.get_mem i)

theorem acc_sum {ι : Type*} (l : List α) (s : Finset ι) (f : α → ι → E) :
    acc l (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, acc l (fun a => f a i) := by
  unfold acc
  rw [sum_comm]

theorem acc_left (l : List α) (f : α → ℝ) (c : ℝ) :
    c * acc l f = acc l (fun a => c * f a) := by rw [acc,mul_sum]; rfl

theorem acc_right (l : List α) (f : α → ℝ) (c : ℝ) :
    acc l f * c = acc l (fun a => f a * c) := by rw [acc,sum_mul]; rfl

theorem acc_add (l : List α) (f g : α → E) :
    acc l (fun a => f a + g a) = acc l f + acc l g := sum_add_distrib

theorem acc_sub (l : List α) (f g : α → ℝ) :
    acc l (fun a => f a - g a) = acc l f - acc l g := by unfold acc; rw [sum_sub_distrib]

theorem acc_cast {α : Type} (l : List α) (f : α → ℤ) :
    (total f l:ℝ) = acc l (fun a => (f a:ℝ)) := by
  induction l with
  | nil => simp [total,acc_nil]
  | cons x l ih => rw [total,Int.cast_add,ih,acc_cons]

theorem acc_cont {X : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [ContinuousAdd E] {l : List α} {f : α → X → E} (h : ∀ a ∈ l, Continuous (f a)) :
    Continuous (fun x => acc l (fun a => f a x)) :=
  continuous_finsetSum _ fun i _ => h _ (l.get_mem i)

structure Good (r : Row) : Prop where
  bound : r.t ≤ 8
  order : r.blocks.Pairwise (fun a b => a.i < b.i)
  sizes : ∀ b ∈ r.blocks, b.i ≤ 9
  entries : ∀ b ∈ r.blocks, ∀ a ∈ b.entries, a.1 ≤ r.t+b.i

theorem good {r : Row} (hr : r ∈ rows) : Good r := by
  have hv := valid
  rw [legal,Bool.and_eq_true,List.all_eq_true] at hv
  have hh := hv.2 r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.pairwise_map] at hh
  exact ⟨hh.1.1,hh.1.2,fun b hb => (hh.2 b hb).1.1.1,
    fun b hb a ha => ((hh.2 b hb).2 a ha).1.2⟩

theorem Good.injective {r : Row} (h : Good r) :
    Function.Injective (fun i => (r.blocks.get i).i) := by
  have hs : StrictMono (fun i => (r.blocks.get i).i) :=
    fun i j hij => List.pairwise_iff_getElem.mp h.order i.val j.val i.isLt j.isLt hij
  exact hs.injective

theorem Good.len {r : Row} (h : Good r) : r.blocks.length ≤ 10 := by
  let f (i : Fin r.blocks.length) : Fin 10 :=
    ⟨(r.blocks.get i).i,Nat.lt_succ_of_le (h.sizes _ (r.blocks.get_mem i))⟩
  have ht : Function.Injective f := fun _ _ he => h.injective (congrArg Fin.val he)
  simpa using Fintype.card_le_of_injective f ht

def unitScale (t : ℕ) := ((2:ℝ)^t * t.factorial) / (den:ℝ)^2

def ellPrice (r : Row) := (r.ell:ℝ)^2 / (den:ℝ)^2

theorem den_pos : (0:ℝ) < den := by unfold den; positivity

theorem unitScale_pos (t : ℕ) : 0 < unitScale t := by
  have := den_pos
  unfold unitScale
  positivity

theorem ellPrice_bound : acc rows ellPrice < 890020/1000000 := by
  have he : acc rows ellPrice = (etaNum rows:ℝ) / (den:ℝ)^2 := by
    rw [etaNum,acc_cast,div_eq_mul_inv,acc_right]
    refine acc_congr fun r _ => ?_
    rw [ellPrice,div_eq_mul_inv,sq (r.ell:ℝ),Int.cast_mul]
  have hp : (1000000:ℝ)*etaNum rows < 890020 * (den:ℝ)^2 := by exact_mod_cast price
  rw [he,div_lt_div_iff₀ (pow_pos den_pos _) (by norm_num)]
  rwa [mul_comm]

end FCI.Cert
