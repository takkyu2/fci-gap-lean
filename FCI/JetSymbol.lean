module

public import FCI.MotionGauge

/-!
# Exponential Fourier tails of all single-cell jets, by Cauchy estimates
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

open Metric
variable (i : Fin 2) (p : Site)

def atomAt (i : Fin 2) (p : Site) (z : ℂ) := orbitalAtom i z p

theorem atom_entire : Differentiable ℂ (atomAt i p) := by
  unfold atomAt orbitalAtom expo Frame.orb
  split <;> fun_prop

theorem atom_diff (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n (atomAt i p)) :=
  ContDiff.differentiable_iteratedDeriv n ((atom_entire i p).contDiff (n := ⊤)) (by simp)

theorem jet_bound (n : ℕ) {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖iteratedDeriv n (atomAt i p) w‖ ≤ (n.factorial:ℝ) * (rho p * envelope (1+R)) := by
  have ht (y : ℂ) (hy : y ∈ sphere w 1) : ‖atomAt i p y‖ ≤ rho p * envelope (1+R) := by
    rw [mem_sphere,dist_eq_norm] at hy
    have hi : ‖y‖ ≤ 1+R := by linarith only [hy,hw,norm_le_norm_sub_add y w]
    have := (norm_nonneg w).trans hw
    exact (orbital_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left (by unfold envelope; gcongr) (exp_pos _).le)
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    zero_lt_one (atom_entire i p).diffContOnCl ht

theorem jet_series (n : ℕ) :
    HasSum (fun p => character p k * iteratedDeriv n (atomAt i p) w)
      (iteratedDeriv n (theta i k.1 k.2) w) := by
  induction n generalizing w with
  | zero => simpa only [iteratedDeriv_zero] using! orbital_series i w k
  | succ n ih =>
    let R := ‖w‖+1
    have hw : w ∈ ball (0:ℂ) R := by simp [R]
    let a (m : ℕ) (p : Site) (z : ℂ) := character p k * iteratedDeriv m (atomAt i p) z
    have he (p : Site) (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
        ‖a (n+1) p z‖ ≤ ((n+1).factorial:ℝ) * (rho p * envelope (1+R)) := by
      unfold a
      rw [norm_mul,Harmonic.unit,one_mul]
      exact jet_bound _ _ _ _ (mem_ball_zero_iff.mp hz).le
    have h := (rho_sum.mul_right (envelope (1+R))).mul_left ((n+1).factorial:ℝ)
    have hd := hasDerivAt_tsum_of_isPreconnected (g := a n) (g' := a (n+1)) h isOpen_ball
      (convex_ball (0:ℂ) R).isPreconnected
      (fun p z _ => by unfold a; rw [iteratedDeriv_succ]; exact ((atom_diff i p n z).hasDerivAt.const_mul _))
      he hw (ih w).summable hw
    have hh : (fun z => ∑' p, a n p z) = iteratedDeriv n (theta i k.1 k.2) :=
      funext fun z => (ih z).tsum_eq
    rw [hh] at hd
    rw [iteratedDeriv_succ,hd.deriv]
    exact (h.of_norm_bounded (fun p => he p w hw)).hasSum

end Motion
end FCI.Box
