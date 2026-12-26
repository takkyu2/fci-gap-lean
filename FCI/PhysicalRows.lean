module

public import FCI.MergePairs

/-!
# The physical columns belong to the certified real row space
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace FCI.Cert

theorem determinant_mem (d : ℕ) (f : Quad) (a b c e : ℕ) :
    (fun i => determinant d i f a b c e) ∈ space d := by
  unfold determinant
  by_cases h : a<b ∧ b<c ∧ c<e ∧ a+b+c+e=d+1
  · simp only [ite_eq_left h]
    have hr : (fun i => (contact d a b c e i:ℝ)) ∈ space d :=
      Submodule.subset_span ⟨a,b,c,e,h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩
    exact (space d).smul_mem (2*f a b c e) hr
  · simp only [ite_eq_right h]
    exact (space d).zero_mem

theorem sum_mem_space {α : Type*} {d : ℕ} {s : Finset α}
    {F : ℕ → α → ℝ} (h : ∀ a, (fun i => F i a) ∈ space d) :
    (fun i => ∑ a ∈ s, F i a) ∈ space d := by
  have ht : (∑ a ∈ s, fun i => F i a) ∈ space d :=
    (space d).sum_mem (fun a _ => h a)
  simpa only [show (∑ a ∈ s, fun i => F i a) = (fun i => ∑ a ∈ s, F i a) by
    ext; simp] using ht

theorem contact_mem (d : ℕ) (f : Quad) (s : Finset ℕ) :
    (fun i => sum4 s (determinant d i f)) ∈ space d := by
  unfold sum4
  apply sum_mem_space
  intro a
  apply sum_mem_space
  intro b
  apply sum_mem_space
  intro c
  apply sum_mem_space
  exact determinant_mem d f a b c

end FCI.Cert

namespace FCI.Box
open Hol

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem on_rows : OnRows t v := by
  intro d _ hd z
  refine ⟨_,Cert.contact_mem d (slaterTest t v z) (range (d+2)),fun i hi => ?_⟩
  simp only [mem_range,Cert.dim] at hi
  rw [slater_sum,Cert.contact_sum (slater_alt t v z) _ hd (by omega : 2*i+1 ≤ d)]

theorem cross_paid :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v : Space L H,
        doublePair t v + 1/200 * mContact t v ≤
          ‖mOperator L H t v‖^2 + 91/100 * anchor t v 26 := by
  obtain ⟨m₁,h₁⟩ := cross_square
  obtain ⟨m₂,h₂⟩ := eventually_atTop.mp four_slack
  refine ⟨max m₁ m₂,fun L H _ _ hl hh t v => ?_⟩
  have h := h₁ L H ((le_max_left ..).trans hl) ((le_max_left ..).trans hh) t v
  have g := paid_cross t v ((le_max_right ..).trans hl) ((le_max_right ..).trans hh)
    (h₂ m₂ le_rfl) (on_rows t v)
  linarith only [h,g,mContact_nonneg t v,anchor_nn t v 26]

end FCI.Box
