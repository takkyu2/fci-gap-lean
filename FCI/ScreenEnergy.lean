module

public import FCI.Instrument

/-!
# Removing the near part of the physical auxiliary Hamiltonian

The cost is an additive error times the *input squared norm*, which
will later be the probability weight of the detected contact.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
namespace FCI.Box.Screen
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] {P : Envelope} {f : Cell L H → ℝ}
    {J : Type} [Fintype J] {T : Space L H → J → Space L H}

theorem one_energy (hp : Instrument P) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (ht : Loss (transmit f) T) (t : Twist) (x : Cell L H) (i : Kind) (v : Space L H) :
    ∑ j, (∫ z in tile 1 1 0, intensity i z * ‖hit t x i z (T v j)‖^2) ≤
    (1-f x^2) * (∫ z in tile 1 1 0, intensity i z * ‖hit t x i z v‖^2) +
      2 * (lossCost P * fee P.r f x * ‖v‖^2) := by
  let W := lossCost P * fee P.r f x * ‖v‖^2
  have hn : 0 ≤ W := mul_nonneg (mul_nonneg (lossCost_nn P) (fee_nn ..)) (sq_nonneg _)
  have hs := compact_tile 1 1 0
  have he : IntegrableOn (fun _ : ℂ => 2/π * W) (tile 1 1 0) :=
    continuous_const.continuousOn.integrableOn_compact hs
  have hc : (∫ _ in tile 1 1 0, 2/π * W) = 2 * W := by
    rw [setIntegral_const,area,smul_eq_mul,Nat.cast_one]; field_simp
  have hi := (event_int t x i v).const_mul (1-f x^2)
  let F := fun j z => intensity i z * ‖hit t x i z (T v j)‖^2
  have hj (j) (_ : j ∈ univ) : IntegrableOn (F j) (tile 1 1 0) := event_int ..
  rw [← integral_finsetSum _ (f := F) hj,← show (∫ _ in tile 1 1 0, 2/π * W) =
      2 * (lossCost P * fee P.r f x * ‖v‖^2) from hc,
      ← integral_const_mul,← integral_add hi he]
  apply setIntegral_mono_on (integrable_finsetSum _ hj) (hi.add he) hs.measurableSet
  intro z hz
  have hl : 0 < (eventRows t x i z).length := by cases i <;> simp [eventRows,button,leakWord]
  have hb := loss_word hf (hp.localize t x i z hz) hl v
  simp only [F,hit,← mul_sum,ht _ _]
  have hd := mul_le_mul_of_nonneg_left hb (intensity_nn i z)
  unfold qword at hd
  change _ ≤ (1-f x^2) * _ + 2/π * W
  unfold W
  linarith only [hd,mul_le_mul_of_nonneg_right (intensity_le i z) hn]

theorem cell_energy (hp : Instrument P) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (ht : Loss (transmit f) T) (t : Twist) (x : Cell L H) (v : Space L H) :
    ∑ j, cellCost t x (T v j) ≤ (1-f x^2)*cellCost t x v +
      6*lossCost P * fee P.r f x * ‖v‖^2 := by
  have he := sum_le_sum (s := univ) fun i _ => one_energy hp hf ht t x i v
  have hc : Fintype.card Kind = 3 := by simp [Kind]
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,hc,nsmul_eq_mul] at he
  unfold cellCost
  rw [sum_comm]
  exact he.trans_eq (by push_cast; ring)

theorem total_energy (hp : Instrument P) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (ht : Loss (transmit f) T) (t : Twist) {u : Cell L H} {R : ℝ}
    (hu : ∀ x, sep u x ≤ R → f x = 1) (v : Space L H) :
    ∑ j, aux t (T v j) ≤ far t u R v + 6*lossCost P * (∑ x, fee P.r f x) * ‖v‖^2 := by
  simp only [← cell_aux]
  rw [sum_comm,far,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => (cell_energy hp hf ht t x v).trans (add_le_add_left ?_ _)
  split
  · rename_i hx
    simp [hu x hx]
  · exact mul_le_of_le_one_left (cell_nn ..) (sub_le_self _ (sq_nonneg _))

end FCI.Box.Screen
