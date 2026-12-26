module

public import FCI.WeightedCharge

/-!
# Uniform upper bound on the entire auxiliary operator
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {x : Cell L H} {i : Kind}

theorem Instrument.piece_le (h : Instrument P) (t : Twist) (x : Cell L H) (i : Kind)
    (v : Space L H) :
    energy (piece t x i) v ≤ 2 * (P.detectorCost * localCount (2*P.r) x v) := by
  obtain ⟨a⟩ := atomic_exists t x i
  rw [← a.energy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.bound
    (mul_nonneg P.detectorCost_nn (localCount_nn ..)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((h.localize t x i _ (a.inside j)).charge ?_ v) (a.price_nn j)
  cases i <;> simp [eventRows,button,leakWord]

def Envelope.ceiling (P : Envelope) := 6 * P.detectorCost * volumeSum (2*P.r)

theorem Envelope.ceiling_nn (P : Envelope) : 0 ≤ P.ceiling :=
  mul_nonneg (mul_nonneg (by norm_num) P.detectorCost_nn) (volumeSum_pos _)

theorem Instrument.ceiling (h : Instrument P) (t : Twist) (v : Space L H) :
    aux t v ≤ P.ceiling * countIn univ v := by
  rw [← aux_energy,← energy_pieces,Envelope.ceiling,mul_assoc (6*P.detectorCost)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (localCount_sum
    (mul_pos (by norm_num) P.pos) v) (mul_nonneg (by norm_num) P.detectorCost_nn))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (sum_le_sum (s := univ) fun i _ => h.piece_le t x i v).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Kind = 3 by decide]
  push_cast
  ring

theorem aux_upper :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (v : Space L H),
      aux t v ≤ C * countIn univ v := by
  obtain ⟨P,h⟩ := instrument
  exact ⟨P.ceiling,P.ceiling_nn,fun _ _ => h.ceiling _ _⟩

end FCI.Box
