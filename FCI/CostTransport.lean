module

public import FCI.CostJets

/-!
# Carrying an error through a bounded number of annihilations
-/

@[expose] public section
noncomputable section
namespace FCI.Estimate
open Jets

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] {d : X → ℝ} {v : ∀ x, E x}

theorem small_smul {b : X → ℂ} {B : ℝ} (hb : ∀ x, ‖b x‖ ≤ B)
    (hv : v ∈ small d) : (fun x => b x • v x) ∈ small d := by
  obtain ⟨K,hK,h⟩ := small_iff.mp hv
  refine ⟨B^2*K,by positivity,fun x => ?_⟩
  rw [norm_smul,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (h x) (sq_nonneg _))

theorem small_sum {I : Type*} (s : Finset I) {w : I → ∀ x, E x}
    (h : ∀ i ∈ s, w i ∈ small d) :
    ∃ K ≥ (0:ℝ), ∀ x, ∑ i ∈ s, ‖w i x‖^2 ≤ K * d x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hB,u⟩ := small_iff.mp (h i (Finset.mem_insert_self ..))
    obtain ⟨C,hC,t⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨B+C,add_nonneg hB hC,fun x => by
      rw [Finset.sum_insert hi,add_mul]
      exact add_le_add (u x) (t x)⟩

variable {a : ∀ x, ℕ → E x →ₗ[ℂ] E x} {b : ∀ x, E x →ₗ[ℂ] E x}

structure Through (a : ∀ x, ℕ → E x →ₗ[ℂ] E x) (b : ∀ x, E x →ₗ[ℂ] E x)
    (v : ∀ x, E x) (d : X → ℝ) : Prop where
  base : (fun x => b x (v x)) ∈ small d
  step : ∀ i, ∀ w : ∀ x, E x, (fun x => b x (w x)) ∈ small d →
    (fun x => b x (a x i (w x))) ∈ small d

theorem Rows.through (h : Rows a) (hv : (fun x => b x (v x)) ∈ small d)
    (hc : ∀ x i w, b x (a x i w) = -a x i (b x w)) : Through a b v d := by
  refine ⟨hv,fun i w hw => ?_⟩
  simp_rw [hc]
  exact (small (E := E) d).neg_mem ((h.unif i).preserve hw)

theorem Rows.even (h : Rows a) (hv : (fun x => b x (v x)) ∈ small d)
    (hc : ∀ x i w, b x (a x i w) = a x i (b x w)) : Through a b v d := by
  refine ⟨hv,fun i w hw => ?_⟩
  simp_rw [hc]
  exact (h.unif i).preserve hw

theorem Through.pair (h : Through a b v d) (n i j : ℕ) :
    (fun x => b x (w₂ (a x) (v x) n i j)) ∈ small d := by
  induction n generalizing i j with
  | zero => exact h.step i _ (h.step j _ h.base)
  | succ n ih =>
    simp only [w₂,map_add]
    exact (small d).add_mem (ih (i+1) j) (ih i (j+1))

theorem Through.triple (h : Through a b v d) (n i j k : ℕ) :
    (fun x => b x (w₃ (a x) (v x) n i j k)) ∈ small d := by
  induction n generalizing i j k with
  | zero => exact h.step i _ (h.step j _ (h.step k _ h.base))
  | succ n ih =>
    simp only [w₃,map_add]
    exact (small d).add_mem ((small d).add_mem (ih (i+1) j k) (ih i (j+1) k))
      (ih i j (k+1))

end FCI.Estimate
