module

public import FCI.Bose.Arc.Angle

/-!
# Quantitative balance for a moving edge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x y : Cell L H} {a : Site}
variable {mark : Cell L H → Bool} {m : Bool} {δ R s t l : ℝ}

theorem blend_bound {u v J : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : |u| ≤ J)
    (hv : |v| ≤ J) : |(1-s)*u+s*v| ≤ J := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hv hs.1)).trans_eq (by ring)

theorem curtains_gentle (hd : 0 < δ) (mark : Cell L H → Bool) (a : Site)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (m : Bool) : Gentle δ (curtains δ mark a m s) := by
  have hc (i j : Cell L H) : |cos (angle δ mark i)-cos (angle δ mark j)| ≤ δ*sep i j :=
    (abs_cos_sub_cos_le ..).trans (angle_lip hd mark i j)
  cases m
  · refine ⟨fun i => blend_bound hs (abs_cos_le_one _) (abs_cos_le_one _),fun i j => ?_⟩
    let u := cellOf L H a
    have hz := hc (i-u) (j-u)
    rw [show sep (i-u) (j-u) = sep i j by rw [sub_eq_add_neg,sub_eq_add_neg,sep_add]] at hz
    simp only [curtains,Bool.false_eq_true,↓reduceIte]
    convert blend_bound hs (hc i j) hz using 2
    unfold u
    ring
  · exact ⟨fun _ => abs_sin_le_one _,fun i j =>
      (abs_sin_sub_sin_le ..).trans (angle_lip hd mark i j)⟩

theorem curtains_balanced (hd : 0 < δ) (mark : Cell L H → Bool) (ha : 2*(δ*‖Z a‖) ≤ tiny)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Balanced δ (curtains δ mark a false s) (curtains δ mark a true s) := by
  have h₀ := curtains_gentle hd mark a hs false
  refine ⟨h₀,curtains_gentle hd mark a hs true,fun i => ?_⟩
  let u := cos (angle δ mark i)
  let v := cos (angle δ mark (i-cellOf L H a))
  let p := curtains δ mark a false s i
  have hl : |v-u| ≤ δ*‖Z a‖ :=
    (abs_cos_sub_cos_le ..).trans ((angle_lip hd mark (i-cellOf L H a) i).trans
      (mul_le_mul_of_nonneg_left (sep_le (by abel)) hd.le))
  have hb : |p-u| ≤ δ*‖Z a‖ := by
    rw [show p-u = s*(v-u) from by change (1-s)*u+s*v-u = _; ring,abs_mul,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hl
  have he : p^2 + sin (angle δ mark i)^2-1 = p^2-u^2 := by
    unfold u
    linarith only [cos_sq_add_sin_sq (angle δ mark i)]
  change |p^2+sin (angle δ mark i)^2-1| ≤ tiny
  rw [he,sq_sub_sq,abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans (by
    linarith only [show |p| ≤ 1 from h₀.unit i, show |u| ≤ 1 from abs_cos_le_one _]))
    hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans ha

theorem Balanced.weak {p q : Mask L H} {ε : ℝ} (h : Balanced δ p q)
    (he : δ ≤ ε) : Balanced ε p q :=
  ⟨⟨h.first.unit,fun i j => (h.first.lip i j).trans
      (mul_le_mul_of_nonneg_right he (sep_nn i j))⟩,
    ⟨h.next.unit,fun i j => (h.next.lip i j).trans
      (mul_le_mul_of_nonneg_right he (sep_nn i j))⟩,h.pair⟩

end FCI.Bose.Canonical.Arc
