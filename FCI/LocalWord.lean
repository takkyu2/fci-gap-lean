module

public import FCI.ExchangeBound
public import FCI.SensorGain

/-!
# Uniform local words with one or two centres

The second centre is used when an occupation is measured after
a detection, and it may be separated from the detector by a large distance.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock

structure Envelope where
  r : ℝ
  C : ℝ
  pos : 0 < r
  one : 1 ≤ C

namespace Envelope

variable (P : Envelope)

def M := 1 + rowSum P.r P.C
def B := P.C * P.M
def missCost := missPrice P.M P.B
def swapCost := 2 * clipPrice P.M * (2*P.C)
def τ := (P.M^4 * P.M^4)⁻¹

theorem Cpos : 0 < P.C := lt_of_lt_of_le zero_lt_one P.one
theorem Mge : 1 ≤ P.M := le_add_of_nonneg_right (rowSum_nn P.Cpos.le)
theorem Mpos : 0 < P.M := lt_of_lt_of_le zero_lt_one P.Mge
theorem Bpos : 0 < P.B := mul_pos P.Cpos P.Mpos
theorem miss_nn : 0 ≤ P.missCost := missPrice_nn P.Mpos.le P.Bpos.le
theorem swap_nn : 0 ≤ P.swapCost :=
  mul_nonneg (mul_nonneg (by norm_num) (clipPrice_nn P.Mpos.le)) (mul_nonneg (by norm_num) P.Cpos.le)
theorem τpos : 0 < P.τ := inv_pos.mpr (mul_pos (pow_pos P.Mpos _) (pow_pos P.Mpos _))
theorem τle : P.τ ≤ 1 := inv_le_one_of_one_le₀
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ P.Mge) (one_le_pow₀ P.Mge))

variable {L H : ℕ} [NeZero L] [NeZero H]

def reach (x y z : Cell L H) := decay P.r x z + decay P.r y z
def tail (x y : Cell L H) (S : Finset (Cell L H)) := ∑ z ∈ S, P.reach x y z
def wall (x : Cell L H) (S : Finset (Cell L H)) :=
  if x ∈ S then P.tail x x Sᶜ else P.tail x x S

theorem reach_range (x y z : Cell L H) : P.reach x y z ∈ Set.Icc (0:ℝ) 2 :=
  ⟨add_nonneg (decay_pos ..).le (decay_pos ..).le,
    by unfold reach; linarith [decay_le P.pos.le x z,decay_le P.pos.le y z]⟩
theorem tail_nn (x y : Cell L H) (S : Finset (Cell L H)) : 0 ≤ P.tail x y S :=
  sum_nonneg fun _ _ => (P.reach_range ..).1

theorem rooted_sum {x : Cell L H} {f : Orb (Cell L H) → ℂ} (h : Rooted (2*P.r) P.C x f) :
    ∑ i, ‖f i‖ ≤ P.M := by
  have h' : Rooted P.r P.C x f := fun i =>
    (h i).trans (mul_le_mul_of_nonneg_left (decay_mono (by linarith [P.pos]) _ _) P.Cpos.le)
  exact (h'.sum P.pos P.Cpos.le).trans (le_add_of_nonneg_left zero_le_one)

theorem decay_sq (x y : Cell L H) :
    decay (2*P.r) x y = decay P.r x y * decay P.r x y := by
  simp only [decay,← exp_add]
  congr 1
  ring

theorem pairing {x y : Cell L H} {f g : Orb (Cell L H) → ℂ}
    (hf : Rooted (2*P.r) P.C x f) (hg : Rooted (2*P.r) P.C y g) :
    ‖overlap f g‖ ≤ P.B * decay P.r x y := by
  let h : Orb (Cell L H) → ℂ := fun i => (P.C * decay P.r x i.1:ℝ)
  have he (i) : ‖h i‖ = P.C * decay P.r x i.1 := by
    rw [show h i = ((P.C * decay P.r x i.1 : ℝ):ℂ) from rfl,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg P.Cpos.le (decay_pos ..).le)]
  have hs : ∑ i, ‖h i‖ ≤ P.M :=
    (Rooted.sum P.pos P.Cpos.le (show Rooted P.r P.C x h from
      fun i => (he i).le)).trans (le_add_of_nonneg_left zero_le_one)
  rw [B,mul_right_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (mul_nonneg P.Cpos.le (decay_pos ..).le))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [he,norm_mul,Complex.norm_conj]
  have hk : ‖g i‖ ≤ P.C * decay P.r i.1 y := by
    rw [show decay P.r i.1 y = decay P.r y i.1 by rw [decay,sep_symm,decay]]
    exact (hg i).trans (mul_le_mul_of_nonneg_left (decay_mono (by linarith [P.pos]) _ _) P.Cpos.le)
  apply (mul_le_mul (hf i) hk (norm_nonneg _) (mul_nonneg P.Cpos.le (decay_pos ..).le)).trans
  rw [P.decay_sq]
  have ht := mul_le_mul_of_nonneg_left (decay_comp P.pos.le x i.1 y)
    (mul_nonneg (sq_nonneg P.C) (decay_pos P.r x i.1).le)
  linarith only [ht]

end Envelope

abbrev Word (L H : ℕ) := List (Orb (Cell L H) → ℂ)

structure Active {L H : ℕ} [NeZero L] [NeZero H] (P : Envelope)
    (x y : Cell L H) (fs : Word L H) : Prop where
  length : fs.length ≤ 4
  rows : ∀ f ∈ fs, Rooted (2*P.r) P.C x f ∨ Rooted (2*P.r) P.C y f

variable {L H : ℕ} [NeZero L] [NeZero H] {P : Envelope}
    {x y u : Cell L H} {fs ds : Word L H}

namespace Active

theorem bounded (h : Active P x y fs) : boundedRows P.M fs := by
  intro f hf
  rcases h.rows f hf with a|a <;> exact P.rooted_sum a

theorem pairing (h : Active P x y fs) (k : Active P u u ds) :
    ∀ f ∈ fs, ∀ g ∈ ds, ‖overlap f g‖ ≤ P.B * P.reach x y u := by
  intro f hf g hg
  have hg' := or_self_iff.mp (k.rows g hg)
  rcases h.rows f hf with a|a
  · exact (P.pairing a hg').trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (decay_pos ..).le) P.Bpos.le)
  · exact (P.pairing a hg').trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (decay_pos ..).le) P.Bpos.le)

theorem tail (h : Active P x y fs) (S : Finset (Cell L H)) :
    ∀ f ∈ fs, ∑ i ∈ sites S, ‖f i‖ ≤ 2*P.C * P.tail x y S := by
  intro f hf
  have hb (z : Cell L H) (i : Fin 2) : ‖f (z,i)‖ ≤ P.C * P.reach x y z := by
    rcases h.rows f hf with a|a
    · exact (a _).trans (mul_le_mul_of_nonneg_left ((decay_mono (by linarith [P.pos]) _ _).trans
        (le_add_of_nonneg_right (decay_pos ..).le)) P.Cpos.le)
    · exact (a _).trans (mul_le_mul_of_nonneg_left ((decay_mono (by linarith [P.pos]) _ _).trans
        (le_add_of_nonneg_left (decay_pos ..).le)) P.Cpos.le)
  rw [sites,sum_product,Envelope.tail,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [Fin.sum_univ_two]
  linarith only [hb z 0,hb z 1]

theorem outcome (h : Active P u u ds) (hs : Scaled (word ds)) :
    ∃ c ∈ Set.Icc 0 P.τ, CompleteTest (word ds) c P.τ := by
  have hp := mul_pos (pow_pos P.Mpos 4) (pow_pos P.Mpos 4)
  refine hs.outcomes hp.le ?_ P.τpos (inv_mul_cancel₀ hp.ne').le
  intro v
  rw [← sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((h.bounded.adj P.Mpos.le _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ P.Mge h.length) (norm_nonneg _))) _

end Active

omit [NeZero L] [NeZero H] in
theorem sites_compl (S : Finset (Cell L H)) : (sites S)ᶜ = sites Sᶜ := by
  ext
  simp [sites]

end FCI.Box
