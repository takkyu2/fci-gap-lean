module

public import FCI.TimeTrade

/-!
# Both filtered operators have stretched exponential approximants
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

open Filtering
variable {Δ : ℝ} {r' : ℝ} (b : Window Δ)

def gain (κ V : ℝ) := κ*(V+1)

theorem gain_nn (hv : 0 ≤ V) : 0 ≤ gain b.mass V := mul_nonneg b.mass_nn (by positivity)

theorem gain_ge (hv : 0 ≤ V) : b.mass ≤ gain b.mass V :=
  le_mul_of_one_le_right b.mass_nn (le_add_of_nonneg_left hv)

theorem approx_sqrt {ν : ℝ} (hν : 0 < ν) (h : ‖A‖ ≤ M)
    (he : ∀ z ≥ (1:ℝ), error (Supported.space (sites (inside x (z^2))) 0) A ≤ M*exp (-ν*z)) :
    SqrtTail x 0 ν 1 M A := by
  refine ⟨hν,le_rfl,h,fun z hz => ?_⟩
  obtain ⟨Y,hy,hi⟩ := nearest (Supported.space (sites (inside x (z^2))) 0) A
  refine ⟨Y,hy,hi.symm.le.trans ((he z hz).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (attenuation_mono hν.le
    (show z-1 ≤ z by linarith)) ((norm_nonneg _).trans h)

theorem filter_local (hr : 0 < r) (hm : 0 ≤ M)
    (h : Distributed (Scale.linear L H hr) M K) (hk : star K = K)
    (ha : Series (Scale.linear L H hr) x N A) :
    let V := volumeSum (r/2)
    let ν := exponent b.κ r V M
    SqrtTail x 0 ν 1 (N*gain b.mass V) (filtered b K A) ∧
    SqrtTail x 0 ν 1 (N*gain b.mass V) (transport b K A) := by
  let V := volumeSum (r/2)
  let ν := exponent b.κ r V M
  have hn := ha.nn
  have hv : 0 ≤ V := volumeSum_pos _
  have hp := exponent_pos b hr V hm
  have he (z : ℝ) (hz : 1 ≤ z) :
      error (Supported.space (sites (inside x (z^2))) 0) (filtered b K A) ≤
          N*gain b.mass V*exp (-ν*z) ∧
      error (Supported.space (sites (inside x (z^2))) 0) (transport b K A) ≤
          N*gain b.mass V*exp (-ν*z) := by
    have hi := h.trade b hm hk ha (R := z^2) (one_le_pow₀ hz)
    rw [sqrt_sq (zero_le_one.trans hz)] at hi
    have hj := filter_pair b hk (by positivity) hi
    rw [show N*gain b.mass V*exp (-ν*z) = N*(V+1)*exp (-ν*z)*b.mass by unfold gain; ring]
    exact hj
  exact ⟨approx_sqrt hp ((orbit_mass b hk A).trans
    (mul_le_mul ha.norm (gain_ge b hv) b.mass_nn hn)) (fun z hz => (he z hz).1),
    approx_sqrt hp ((primitive_mass b hk A).trans
    (mul_le_mul ha.norm (gain_ge b hv) b.mass_nn hn)) (fun z hz => (he z hz).2)⟩

end FCI.Radius
