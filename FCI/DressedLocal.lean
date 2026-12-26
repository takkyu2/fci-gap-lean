module

public import FCI.PathInteraction

/-!
# A volume-independent localization estimate for every dressed interaction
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
variable {Δ : ℝ} (b : Window Δ) {W : EndC L H} {s : ℝ} {hr : 0 < r}

def finalRate (κ r M : ℝ) := rate κ r M/8/2

def finalCost (r M : ℝ) :=
  factor b r * movingGain (rate b.κ r M)
    (factor b r * packing (rate b.κ r M)) (rootVolume (finalRate b.κ r M) 0)

theorem finalRate_pos (hr : 0 < r) (hm : 0 ≤ M) : 0 < finalRate b.κ r M :=
  half_pos (div_pos (rate_pos b hr hm) (by norm_num))

theorem finalCost_nn (hr : 0 < r) (hm : 0 ≤ M) : 0 ≤ finalCost b r M := by
  have hf := factor_nn b r
  have hp := packing_pos (rate_pos b hr hm)
  exact mul_nonneg hf (hp.le.trans (movingGain_one (rate_pos b hr hm)
    (mul_nonneg hf hp.le) (rootVolume_nn ..)))

theorem Path.piece_tail (h : Path hr M N K W) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : Series (Scale.linear L H hr) x N A) :
    SqrtTail x 0 (finalRate b.κ r M) 1 (N*finalCost b r M) (piece b K W s A) := by
  have hv := rate_pos b hr h.bound
  have hm := mul_nonneg (factor_nn b r) (packing_pos hv).le
  rw [finalCost,← mul_assoc]
  exact pull_local hv (drive_driven b h.hk h.hw) hm hs
    (fun u hu => h.skew_local b ⟨hu.1,hu.2.trans hs.2⟩)
    (h.filtered_local b hs ha).1

section
omit [NeZero L] [NeZero H]

theorem Series.adjoint {d : Scale L H r V} (h : Series d x M A) :
    Series d x M (star A) := by
  induction h with
  | @atom R A hr ha =>
    have he := Series.atom (d := d) (x := x) hr (A := star A)
      (by simpa only [neg_zero] using ha.adj)
    rwa [norm_adj] at he
  | @plus _ _ A B _ _ hi hj => rw [star_add A B]; exact hi.plus hj
  | mono _ he hi => exact hi.mono he

def herm (A : EndC L H) := ((2:ℂ)⁻¹) • (A + star A)

theorem herm_self (A : EndC L H) : star (herm A) = herm A := by
  rw [herm,star_smul,star_add A (star A),star_star A,star_inv₀,star_ofNat,add_comm]

theorem Series.herm {d : Scale L H r V} (h : Series d x M A) :
    Series d x M (Radius.herm A) := by
  have he := (h.plus h.adjoint).smul (2:ℂ)⁻¹
  rw [norm_inv,Complex.norm_ofNat,show (2:ℝ)⁻¹*(M+M) = M by ring] at he
  exact he

theorem sum_herm (Y : Cell L H → EndC L H) (he : ∑ x, Y x = W) (hw : star W = W) :
    ∑ x, herm (Y x) = W := by
  unfold herm
  rw [← Finset.smul_sum,sum_add_distrib,he]
  have ha : (∑ x, star (Y x)) = W := by
    simpa only [← he,ContinuousLinearMap.star_eq_adjoint,map_sum] using hw
  rw [ha,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

end

theorem Path.summands (h : Path hr M N K W) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ Y : Cell L H → EndC L H, (∑ x, piece b K W s (Y x)) = piece b K W s W ∧
      ∀ x, star (piece b K W s (Y x)) = piece b K W s (Y x) ∧
        SqrtTail x 0 (finalRate b.κ r M) 1 (N*finalCost b r M) (piece b K W s (Y x)) := by
  obtain ⟨Y,hy,he⟩ := h.change
  refine ⟨fun x => herm (Y x),?_,fun x =>
    ⟨piece_self b h.hk h.hw s (herm_self _),h.piece_tail b hs (hy x).herm⟩⟩
  rw [← piece_sum b h.hk h.hw (fun x => herm (Y x)),sum_herm Y he h.hw]

end FCI.Radius
