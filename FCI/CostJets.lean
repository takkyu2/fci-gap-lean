module

public import FCI.CostQuotient

/-!
# Quantitative Wronskian orders modulo a common local cost

The extra pair derivative is charged to the second triple derivative.
The triple argument itself never uses the latter estimate.
-/

@[expose] public section
noncomputable section
namespace FCI.Estimate
open Jets

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)]

structure Rows (a : ∀ x, ℕ → E x →ₗ[ℂ] E x) : Prop where
  unif : ∀ i, Uniform (fun x => a x i)
  anti : ∀ x, Anti (a x)

variable {a : ∀ x, ℕ → E x →ₗ[ℂ] E x}

namespace Rows

def act (h : Rows a) (d : X → ℝ) (i : ℕ) := (h.unif i).action d

theorem anti_act (h : Rows a) (d : X → ℝ) : Anti (h.act d) := by
  intro i j v
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (small (E := E) d) v
  change h.act d i (h.act d j (proj d w)) = -h.act d j (h.act d i (proj d w))
  simp only [act,Uniform.proj_apply,← map_neg]
  exact congrArg (proj d) (funext fun x => h.anti x i j (w x))

theorem pair (h : Rows a) (d : X → ℝ) (v : ∀ x, E x) (n i j : ℕ) :
    w₂ (h.act d) (proj d v) n i j = proj d (fun x => w₂ (a x) (v x) n i j) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [w₂,ih,ih,← map_add]
    rfl

theorem triple (h : Rows a) (d : X → ℝ) (v : ∀ x, E x) (n i j k : ℕ) :
    w₃ (h.act d) (proj d v) n i j k = proj d (fun x => w₃ (a x) (v x) n i j k) := by
  induction n generalizing i j k with
  | zero => rfl
  | succ n ih =>
    rw [w₃,ih,ih,ih,← map_add,← map_add]
    rfl

variable {d : X → ℝ} {v : ∀ x, E x}

theorem triple_cost (h : Rows a)
    (hd : (fun x => a x 0 (a x 1 (v x))) ∈ small d) :
    (∀ n < 2, (fun x => w₃ (a x) (v x) n 0 1 2) ∈ small d) ∧
      (∀ i < 2, ∀ n < 6, (fun x => a x i (w₃ (a x) (v x) n 0 1 2)) ∈ small d) := by
  have hv : Hard (h.act d) (proj d v) := (proj_zero _).mpr hd
  obtain ⟨hp,hq,_⟩ := N3 (h.anti_act d) hv
  constructor
  · intro n hn
    rw [← proj_zero,← h.triple]
    exact hp n hn
  · intro i hi n hn
    have he := hq i hi n hn
    rw [h.triple,act,Uniform.proj_apply] at he
    exact (proj_zero _).mp he

theorem pair_cost (h : Rows a)
    (hd : (fun x => a x 0 (a x 1 (v x))) ∈ small d)
    (ht : (fun x => w₃ (a x) (v x) 2 0 1 2) ∈ small d) :
    (∀ n < 1, (fun x => w₂ (a x) (v x) n 0 1) ∈ small d) ∧
    (∀ i < 2, ∀ n < 4, (fun x => a x i (w₂ (a x) (v x) n 0 1)) ∈ small d) ∧
      (∀ n < 5, (fun x => a x 0 (w₂ (a x) (v x) n 0 1)) ∈ small d) := by
  have hv : Hard (h.act d) (proj d v) := (proj_zero _).mpr hd
  obtain ⟨_,_,_,hq,hr⟩ := N3 (h.anti_act d) hv
  have h3 : w₃ (h.act d) (proj d v) 2 0 1 2 = 0 := by rw [h.triple,proj_zero]; exact ht
  refine ⟨fun n hn => ?_,fun i hi n hn => ?_,fun n hn => ?_⟩
  · obtain rfl : n = 0 := by omega
    exact hd
  · have he := hq i hi n hn
    rw [h.pair,act,Uniform.proj_apply] at he
    exact (proj_zero _).mp he
  · have he := hr h3 n hn
    rw [h.pair,act,Uniform.proj_apply] at he
    exact (proj_zero _).mp he

end Rows
end FCI.Estimate
