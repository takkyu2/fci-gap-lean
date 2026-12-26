module

public import FCI.WindingSum
public import FCI.Cutoff

/-!
# Joint decay of the spatial matrix element and the cutoff error
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

theorem Expands.remainder {r s : ℝ} {a : Site → ℂ} {f : Twist → ℂ}
    (h : Expands r f a) (hs : s ≤ r) (R : ℕ) :
    Budget s (exp (-(r-s)*R)*mass r a)
      (fun t => f t - ∑ z ∈ ball R, character z t * a z) := by
  let b := fun z => if z ∈ ball R then 0 else a z
  have he (z : Site) : cost s b z ≤ exp (-(r-s)*R) * cost r a z := by
    by_cases hz : z ∈ ball R
    · rw [cost,show b z = 0 from ite_eq_left hz,norm_zero,mul_zero]
      exact mul_nonneg (exp_pos _).le (cost_nn ..)
    rw [cost,cost,show b z = a z from ite_eq_right hz,← mul_assoc,weight,weight,← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _)
    have hz' := outside_le (R := R) ⟨z,hz⟩
    change (R:ℝ) ≤ radius z at hz'
    linarith only [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hs)]
  have hu := h.finite.mul_left (exp (-(r-s)*R))
  have hb := hu.of_nonneg_of_le (cost_nn s b) he
  refine ⟨b,⟨hb,fun t => ?_⟩,?_⟩
  · let c := fun z => if z ∈ ball R then character z t * a z else 0
    have hi : HasSum c (∑ z ∈ ball R, character z t * a z) := by
      have hh : HasSum c (∑ z ∈ ball R, c z) :=
        hasSum_sum_of_ne_finset_zero (fun z hz => ite_eq_right hz)
      rwa [sum_congr rfl (show ∀ z ∈ ball R, c z = _ from
        fun z hz => show c z = character z t * a z from ite_eq_left hz)] at hh
    refine ((h.value t).sub hi).congr_fun fun z => ?_
    by_cases hz : z ∈ ball R <;> simp [b,c,hz]
  · exact (hb.tsum_le_tsum he hu).trans_eq (tsum_mul_left ..)

end FCI.Harmonic

namespace FCI.Box
open Harmonic _root_.FCI.Frame

structure HopRate where
  r : ℝ
  pos : 0 < r
  series : ∀ i j, Expands (20*r) (fun t => h t.1 t.2 i j) (fun z => hop z i j)

theorem hopRate : Nonempty HopRate := by
  obtain ⟨r,hr,he⟩ := hop_series
  exact ⟨r/20,by positivity,by rwa [show 20*(r/20) = r by ring]⟩

namespace HopRate

variable {L H : ℕ} [NeZero L] [NeZero H] (p : HopRate)

def C := total (20*p.r)
def tail (R : ℕ) := exp (-(10*p.r)*R)*p.C

theorem nn : 0 ≤ p.C := (mass_nn _ _).trans (mass_le_total _ 0 0)

theorem entry_bound (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    ‖hopping L H t (x,i) (y,j)‖ ≤ decay (5*p.r) x y * p.C := by
  rw [hopping,fold_entry,show 5*p.r = (10*p.r)/2 by ring]
  have h := (p.series i j).lower (show 10*p.r ≤ 20*p.r by linarith only [p.pos])
  have hi := h.finite.tsum_le_tsum (cost_mono
    (show 10*p.r ≤ 20*p.r by linarith only [p.pos]) _) (p.series i j).finite
  exact entry_decay (by linarith only [p.pos] : 0 ≤ 10*p.r)
    ⟨_,h,hi.trans (mass_le_total ..)⟩ t x y

theorem tail_bound (R : ℕ) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    ‖fold L H t (fun u v => cut R u v - h u v) (x,i) (y,j)‖ ≤
      decay (5*p.r) x y * p.tail R := by
  have ht := (p.series i j).remainder (show 10*p.r ≤ 20*p.r by linarith only [p.pos]) R
  rw [show 20*p.r-10*p.r = 10*p.r by ring] at ht
  have hu : Budget (10*p.r) (p.tail R) (fun w => h w.1 w.2 i j - cut R w.1 w.2 i j) := by
    simp only [cut_entry]
    exact ht.mono (mul_le_mul_of_nonneg_left (mass_le_total ..) (exp_pos _).le)
  rw [fold_entry,show 5*p.r = (10*p.r)/2 by ring]
  simp only [fibre,Matrix.sub_apply]
  exact entry_decay (by linarith only [p.pos] : 0 ≤ 10*p.r)
    (show Budget (10*p.r) (p.tail R) (fun w => cut R w.1 w.2 i j - h w.1 w.2 i j) from
      by simpa only [neg_sub] using hu.neg) t x y

end HopRate
end FCI.Box
