module

public import FCI.JetSymbol
public import FCI.MotionRate

/-!
# A common exponential rate for the moving generator
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable (k : Twist) (u v z w : ℂ)

variable {r : ℝ}

theorem bar_local {f : Twist → ℂ} (h : Local r f) : Local r (fun t => conj (f t)) := by
  obtain ⟨a,h⟩ := h
  refine ⟨fun z => conj (a (-z)),?_,fun t => ?_⟩
  · apply (Equiv.neg Site).summable_iff.mp
    simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,Harmonic.cost,Harmonic.weight,radius_neg,
      Complex.norm_conj] using! h.finite
  · apply (Equiv.neg Site).hasSum_iff.mp
    have he : HasSum (fun z => conj (character z t * a z)) (conj (f t)) :=
      (h.value t).map (starRingEnd ℂ).toAddMonoidHom continuous_star
    simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,map_mul,character_conj] using! he

theorem jet_local (hr : r ≤ 1/160) (i : Fin 2) (n : ℕ) :
    Local r (fun k => iteratedDeriv n (theta i k.1 k.2) 0) := by
  let a := fun p => iteratedDeriv n (atomAt i p) 0
  refine ⟨a,?_,fun t => jet_series t _ i n⟩
  apply ((rho_exp.mul_right (envelope (1+0))).mul_left (n.factorial:ℝ)).of_nonneg_of_le
    (cost_nn _ _)
  intro p
  apply (cost_mono hr _ _).trans
  rw [Harmonic.cost]
  refine (mul_le_mul_of_nonneg_left (jet_bound 0 i p n (show ‖(0:ℂ)‖ ≤ 0 by simp))
    (weight_pos _ _).le).trans_eq ?_
  ring

theorem speed_local (hr : 0 ≤ r) (hs : r ≤ 1/160) (i j : Fin 2) :
    Local r (fun k => rawSpeed k v i j) := by
  have he : Local r (fun t => deriv (theta j t.1 t.2) 0) := by
    simpa only [iteratedDeriv_one] using jet_local hs j 1
  have hf : Local r (fun t => deriv (deriv (theta j t.1 t.2)) 0) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using jet_local hs j 2
  have hg : Local r (fun t => theta j t.1 t.2 0) := by
    simpa only [iteratedDeriv_zero] using jet_local hs j 0
  unfold rawSpeed
  simp only [of_apply]
  apply (Local.const r _).mul hr
  by_cases h : i = 0
  · simp only [h,ite_true]; exact (Local.const r _).mul hr he
  simp only [h,ite_false]
  exact ((Local.const r _).mul hr hf).sub ((Local.const r _).mul hr hg)

theorem omega_local (hr : 0 ≤ r) (hs : r ≤ 1/160)
    (hF : Local r (fun k => (F k.1 k.2:ℂ)⁻¹)) (i j : Fin 2) :
    Local r (fun k => omega k v i j) := by
  have hh (p q : Fin 2) : Local r (fun k => partner (rawSpeed k v) p q) := by
    fin_cases p <;> fin_cases q <;>
      simp [partner,adjugate_fin_two,conjTranspose_apply,← starRingEnd_apply] <;>
      first | exact bar_local (speed_local v hr hs _ _) |
        exact (bar_local (speed_local v hr hs _ _)).neg
  have he (p q : Fin 2) : Local r (fun k => edgeRate k v p q) :=
    hF.mul hr ((speed_local v hr hs p q).add (hh p q))
  exact (Local.const r ((2:ℂ)⁻¹)).mul hr ((he i j).sub (bar_local (he j i)))

end Motion
end FCI.Box
