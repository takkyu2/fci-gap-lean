module

public import FCI.MotionTails

/-!
# Summing the commutator of an interior test with a seam perturbation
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

open Flow

variable {r M N ν l d s : ℝ} {c : Cell L H} {A : EndC L H}

def edgeLoss (L H : ℕ) (ν d : ℝ) :=
  ((L:ℝ)*H)*extent L H*attenuation ν d

omit [NeZero L] [NeZero H] in
theorem edgeLoss_nn : 0 ≤ edgeLoss L H ν d :=
  mul_nonneg (mul_nonneg (by positivity) extent_pos.le) (attenuation_pos ..).le

theorem interior_split (hc : Mesh.Clear c (32*d^2)) (hd : l ≤ d) (hl : 1 ≤ l)
    (hv : 0 < ν) (hr : ν ≤ r) (x : Cell L H) :
    ∃ m, Mesh.Clear x m ∧
      exp (-(r/4)*m) * attenuation ν (clearance l (rootDist c x)) ≤ attenuation ν d := by
  have h1 := hl.trans hd
  by_cases hx : rootDist c x ≤ 4*d
  · refine ⟨16*d^2,Mesh.Clear.near (x := c) (R := 16*d^2) (by rw [show 16*d^2+16*d^2 = 32*d^2 by ring]; exact hc)
      (by positivity) ?_,?_⟩
    · rw [← rootDist_sq]
      exact (pow_le_pow_left₀ (rootDist_nn c x) hx 2).trans_eq (by ring)
    refine (mul_le_of_le_one_right (exp_pos _).le
      (attenuation_le hv.le (clearance_nn ..))).trans (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul hr (show d ≤ 4*d^2 by nlinarith) (by linarith : 0 ≤ d)
      (hv.le.trans hr)]
  refine ⟨0,clear_zero x,?_⟩
  rw [mul_zero,exp_zero,one_mul]
  exact attenuation_mono hv.le (le_trans (by linarith : d ≤ rootDist c x/2-l)
    (le_max_right ..))

theorem edge_sum (ha : SqrtTail c 0 ν l M A) (hc : Mesh.Clear c (32*d^2))
    (hd : l ≤ d) (hr : ν ≤ r) (hn : 0 ≤ N)
    (F : Cell L H → EndC L H)
    (hf : ∀ x m, Mesh.Clear x m → SqrtTail x 0 ν 1 (toll L H s r m * N) (F x)) :
    ‖adjointAction A (∑ x, F x)‖ ≤ |s| * (6*M*N*edgeLoss L H ν d) := by
  rw [map_sum]
  refine (norm_sum_le ..).trans ?_
  have hb (x) : ‖adjointAction A (F x)‖ ≤
      |s| * (6*M*N*extent L H*attenuation ν d) := by
    obtain ⟨m,hx,he⟩ := interior_split hc hd ha.one ha.pos hr x
    rw [action]
    have hm := ha.nn
    have hE : 0 < extent L H := extent_pos
    exact (ha.commutator_norm ((hf x m hx).mono ha.one le_rfl)).trans
      (le_trans (by unfold toll; ring_nf; exact le_rfl)
        ((mul_le_mul_of_nonneg_left he (show 0 ≤ |s| * (6*M*N*extent L H) by positivity)).trans_eq
          (by ring)))
  refine (sum_le_sum (fun i _ => hb i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,edgeLoss]
  ring

end Motion
end FCI.Box
