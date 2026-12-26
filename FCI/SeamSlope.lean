module

public import FCI.SeamAngle

/-!
# Differentiating the physical seam in the full Fock space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

open Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

theorem phase_line (x : Cell L H) (s : Config L H) (t d : Twist) (u : ℝ) :
    phaseSum x s (t+u • d) = phaseSum x s t + u * phaseSum x s d := by
  rw [phaseSum,phaseSum,phaseSum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [angle,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem seam_derivative (x : Cell L H) (d t : Twist) :
    Along (seamUnit x) d t (-(seamUnit x t * gate x d)) := by
  let J : (Config L H → ℂ) →ₗ[ℂ] EndC L H :=
    act.comp (Matrix.diagonalLinearMap _ _ _)
  have h : HasDerivAt (fun u : ℝ => fun s => cis (phaseSum x s (t + u • d)))
      (fun s => cis (phaseSum x s t) * ((phaseSum x s d:ℂ)*Complex.I)) 0 := by
    apply hasDerivAt_pi.mpr
    intro s
    simp only [phase_line]
    simpa only [cis,one_mul,zero_mul,add_zero] using!
      (((((hasDerivAt_id' (0:ℝ)).mul_const (phaseSum x s d)).const_add
        (phaseSum x s t)).ofReal_comp).mul_const Complex.I).cexp
  have he := (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h
  rw [seam_eq,gate,diag_mul]
  simp only [mul_neg]
  change Along _ _ _ (-J (-fun s => cis (phaseSum x s t) * ((phaseSum x s d:ℂ)*Complex.I)))
  rw [map_neg,neg_neg]
  exact he

theorem phased_derivative (x : Cell L H) (d t : Twist) (A : EndC L H) :
    Along (phased seamUnit x A) d t (bracket (gate x d) (phased seamUnit x A t)) := by
  have h := seam_derivative x d t
  have hs : Along (fun t => star (seamUnit x t)) d t (gate x d * star (seamUnit x t)) := by
    have he := (show HasDerivAt _ _ _ from h).star
    rw [star_neg,star_mul,gate_skew] at he
    erw [_root_.neg_mul (gate x d) (star (seamUnit x t)),neg_neg] at he
    exact he
  have hz : Along (fun _ => A) d t 0 := hasDerivAt_const _ _
  unfold phased
  simp only [Flow.pull_apply,bracket]
  have he := (hs.product hz).product h
  erw [mul_zero,add_zero,_root_.mul_neg (star (seamUnit x t) * A) (seamUnit x t * gate x d),← sub_eq_add_neg] at he
  simpa only [mul_assoc] using! he

theorem phased_gate (x : Cell L H) (d t : Twist) :
    Flow.pull (seamUnit x t) (gate x d) = gate x d := by
  rw [Flow.pull_apply,mul_assoc,(gate_comm x d t).eq,← mul_assoc,(seam_unit x t).1,one_mul]

theorem phased_local (x : Cell L H) (d t : Twist) (A : EndC L H) :
    Along (phased seamUnit x A) d t (phased seamUnit x (bracket (gate x d) A) t) := by
  unfold phased
  rw [pull_bracket (seam_unit x t),phased_gate]
  exact phased_derivative x d t A

end Flux
end FCI.Box
