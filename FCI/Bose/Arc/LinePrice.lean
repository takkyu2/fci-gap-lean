module

public import FCI.Bose.Arc.Changes
public import FCI.Bose.Spin.Hops

/-!
# Uniform control of one spin annihilation row and its variation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}
open _root_.FCI.Frame
variable {q e : ℤ} {a : Site}
variable {A' B' : EndD L H} {u w C P : ℝ}
variable [NeZero L] [NeZero H] {f g : SiteId L H → ℂ} {i : Index L H} {j : SiteId L H}

def rowCap (r C : ℝ) := 4*volumeSum r*C

theorem cap_nn (r : ℝ) (h : 0 ≤ C) : 0 ≤ rowCap r C :=
  mul_nonneg (mul_nonneg (by norm_num) (volumeSum_pos _)) h

theorem sites_le (hr : 0 < r) (hc : 0 ≤ C) (x : Cell L H) :
    ∑ j : SiteId L H, C * decay r x j.2.1 ≤ rowCap r C := by
  rw [rowCap]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  have he := decay_sum hr x
  rw [Fintype.sum_prod_type] at he
  linarith only [mul_le_mul_of_nonneg_left he hc]

theorem lower_local (hr : 0 < r) (x : Cell L H) (j : SiteId L H) :
    Spin.Supported (towers ((fast L H hr).region x (sep x j.2.1))) 1
      (boundedOp (Bose.lower j)) :=
  Spin.Body.lower (mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,mem_univ _⟩⟩)

theorem raising (hr : 0 < r) (j : SiteId L H) :
    Packet (fast L H hr) j.2.1 (-1) 1 (boundedOp (Bose.raise j)) := by
  have h : Spin.Supported (towers ((fast L H hr).region j.2.1 0)) (-1)
      (boundedOp (Bose.raise j)) :=
    Spin.Body.raise (mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨inside_center le_rfl _,mem_univ _⟩⟩)
  refine (Packet.atom le_rfl h).mono ?_
  rw [mul_zero,exp_zero,mul_one]
  exact Spin.raise_bound _

omit [NeZero L] [NeZero H] in
theorem to_row (f : SiteId L H → ℂ) :
    boundedOp (Bose.row f) = ∑ j, f j • boundedOp (Bose.lower j) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  exact Bose.row_apply f v

theorem row_change (hr : 0 < r) (hc : 0 ≤ C) (hu : 0 ≤ u)
    (h : ∀ j, Price u (C * decay (5*r) x j.2.1) (f j) (g j)) :
    Changes (fast L H hr) x 1 (rowCap r C) u (boundedOp (Bose.row f)) (boundedOp (Bose.row g)) := by
  rw [to_row,to_row]
  refine Changes.mono (Changes.sum ?_) hu (sites_le hr hc x)
  intro j _
  have he := Changes.atom (d:=fast L H hr) (x:=x) (sep_nn ..) (lower_local hr x j)
    (Spin.lower_bound _) (h j)
  rw [mul_assoc C,Box.decay,← exp_add,show -(5*r)*sep x j.2.1 + 4*r*sep x j.2.1 =
    -r*sep x j.2.1 by ring] at he
  exact he

theorem Price.smul {z z₁ z₂ : ℂ} (h : Price u M z₁ z₂) (hz : ‖z‖ ≤ 1) :
    Price u M (z • z₁) (z • z₂) :=
  ⟨by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.left,
    by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.right,
    by rw [← smul_sub,norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h.diff⟩

open JetSeries Radial

theorem envelope_le (z : ℂ) : ‖envelope z‖ ≤ 1 := by
  have ht : factor ≤ 1 := by
    have h := factor_sq
    unfold reserve at h
    nlinarith
  have hw : envelopeAt (small z) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖small z‖])
  rw [envelope,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos factor_pos]
  exact (mul_le_of_le_one_left factor_pos.le hw).trans ht

end FCI.Bose.Canonical.Arc
