module

public import FCI.MotionDrive
public import FCI.RateSymbol

/-!
# Control of the position-independent part of the staggered velocity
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
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Screen

omit [NeZero L] [NeZero H] in
theorem hop_entry (x y : Cell L H) (i j : Fin 2) :
    hop L H θ v (x,i) (y,j) = entry θ (fun k => omega k v i j) x y :=
  fold_entry θ (fun p q => omega (p,q) v) x y i j

omit [NeZero L] [NeZero H] in
theorem hop_decay : ∃ r > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ i j,
    Budget r C (fun k => omega k v i j) := by
  obtain ⟨r,hr,hb,hf,_⟩ := common_rate
  choose c hc using fun i j => (omega_local v hr.le hb hf.locality i j).budget
  refine ⟨r,hr,∑ i, ∑ j, c i j,sum_nonneg fun i _ => sum_nonneg fun j _ => (hc i j).nn,
    fun i j => (hc i j).mono ?_⟩
  exact (single_le_sum (f := c i) (fun k _ => (hc i k).nn) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, c a b) (fun a _ => sum_nonneg
      (fun b _ => (hc a b).nn)) (mem_univ i))

omit [NeZero L] [NeZero H] in
theorem symbol_cont {r : ℝ} {f : Twist → ℂ} (h : Local r f) : Continuous f := by
  obtain ⟨a,ha⟩ := h
  simp_rw [show f = fun k => ∑' p, character p k * a p from
    funext fun k => (ha.value k).tsum_eq.symm]
  exact continuous_tsum (fun p => (character_smooth p).continuous.mul continuous_const)
    ha.absolute (fun p _ => by rw [norm_mul,Harmonic.unit,one_mul])

omit [NeZero L] [NeZero H] in
theorem hop_cont (x y : Index L H) : Continuous (fun θ => hop L H θ v x y) := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  obtain ⟨_,_,_,_,h⟩ := hop_decay v
  simp only [hop_entry,entry]
  refine continuous_const.mul (continuous_finsetSum _ fun p _ =>
    (chi_smooth p _).continuous.mul ((symbol_cont (h i j).locality).comp ?_))
  exact (freq_smooth contDiff_fst p.1).continuous.prodMk (freq_smooth contDiff_snd p.2).continuous

omit [NeZero L] [NeZero H] in
theorem angle_cont : Continuous (fun s : ℝ => angle L H θ (s*v)) := by
  simp only [angle,kick_scale]
  fun_prop

end Motion
end FCI.Box
