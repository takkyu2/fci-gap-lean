module

public import FCI.OrderRadius

/-!
# Distributed perturbations and the local generator along an interpolation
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
variable {Δ : ℝ} (b : Window Δ) {W : EndC L H} {s : ℝ}

omit [NeZero L] [NeZero H] in
theorem transport_sum (hk : star K = K) {I : Type*} [Fintype I] (F : I → EndC L H) :
    transport b K (∑ i, F i) = ∑ i, transport b K (F i) := by
  have he (t) : primitive K (∑ i, F i) t = ∑ i, primitive K (F i) t := by
    simp only [primitive,Flow.orbit,map_sum]
    exact intervalIntegral.integral_finsetSum (f := fun i => orbit K (F i))
      (fun i _ => (orbit_cont ..).intervalIntegrable ..)
  simp only [Flow.transport,Flow.average,he]
  have hh (t) : b.w t • (∑ i, primitive K (F i) t) = ∑ i, b.w t • primitive K (F i) t :=
    Finset.smul_sum
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => primitive_int b hk (F i))]
  exact Finset.smul_sum

structure Path (hr : 0 < r) (M N : ℝ) (K W : EndC L H) : Prop where
  base : Distributed (Scale.linear L H hr) M K
  change : Distributed (Scale.linear L H hr) N W
  hk : star K = K
  hw : star W = W
  bound : 0 ≤ M
  size : 0 ≤ N
  small : N ≤ 1

def rate (κ r M : ℝ) := exponent κ r (volumeSum (r/2)) (M+1)
def factor (b : Window Δ) (r : ℝ) := gain b.mass (volumeSum (r/2))

theorem rate_pos (hr : 0 < r) (hm : 0 ≤ M) : 0 < rate b.κ r M :=
  exponent_pos b hr _ (by positivity : 0 ≤ M+1)

theorem factor_nn (r : ℝ) : 0 ≤ factor b r := gain_nn b (volumeSum_pos _)

namespace Path

variable {hr : 0 < r} (h : Path hr M N K W)
include h

theorem ramp_budget (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Distributed (Scale.linear L H hr) (M+1) (ramp K W s) := by
  rw [Flow.ramp,← Complex.coe_smul]
  refine h.base.add ((h.change.mul _).mono ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left h.size hs.2).trans h.small

theorem filtered_local (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : Series (Scale.linear L H hr) x N A) :
    SqrtTail x 0 (rate b.κ r M) 1 (N*factor b r) (filtered b (ramp K W s) A) ∧
    SqrtTail x 0 (rate b.κ r M) 1 (N*factor b r) (transport b (ramp K W s) A) :=
  filter_local b hr (add_nonneg h.bound zero_le_one) (h.ramp_budget hs)
    (ramp_self h.hk h.hw s) ha

theorem skew_local (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Distributed (Scale.rooted L H (show 0 < rate b.κ r M/8 from
      div_pos (rate_pos b hr h.bound) (by norm_num)))
      (factor b r * packing (rate b.κ r M)) (drive b K W s) := by
  obtain ⟨F,hf,he⟩ := h.change
  have hv := rate_pos b hr h.bound
  refine ⟨fun x => transport b (ramp K W s) (F x),fun x => ?_,?_⟩
  · exact (root_series hv (h.filtered_local b hs (hf x)).2).mono
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (factor_nn b r) h.small)
        (packing_pos hv).le)
  rw [← transport_sum b (ramp_self h.hk h.hw s),he]
  rfl

end Path
end FCI.Radius
