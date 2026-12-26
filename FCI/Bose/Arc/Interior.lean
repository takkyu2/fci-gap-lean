module

public import FCI.Bose.Arc.Assemble

/-!
# Interior of a scheduled rotation, including the periodic boundary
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
variable {q : Cell L H → ℂ} {B : ℝ} {θ : Twist}

variable {b : ℝ}

theorem short_plus (hl : 2*l < L) (hh : 2*l < H) {d : Site}
    (hx : sep c x + ‖Z d‖ ≤ l) :
    short (x+cellOf L H d-c) = short (x-c)+d := by
  let y := x+cellOf L H d
  have he : cellOf L H (short (y-c)-(short (x-c)+d)) = 0 := by
    rw [map_sub,map_add,short_projects,short_projects]
    unfold y
    abel
  have hy : sep c y ≤ l := (sep_le (u:=short (x-c)+d)
    (by rw [map_add,short_projects]; unfold y; abel)).trans (by
      rw [Z_add]; exact (norm_add_le ..).trans hx)
  have hb : ‖Z (short (y-c)-(short (x-c)+d))‖ ≤ 2*l := by
    rw [sub_eq_add_neg (short (y-c)),Z_add,Z_neg,← sub_eq_add_neg,Z_add]
    exact (norm_sub_le ..).trans ((add_le_add hy ((norm_add_le ..).trans hx)).trans_eq (by ring))
  exact sub_eq_zero.mp (cellOf_small he (hb.trans_lt hl) (hb.trans_lt hh))

theorem inside_bias (hl : 2*l < L) (hh : 2*l < H)
    (hq : ∀ z, sep c z ≤ l → q z-q c = skew (Z (short (z-c))) (Z a))
    {d : Site} (hx : sep c x + ‖Z d‖ ≤ l) :
    (design θ δ a mark q).bias (x+cellOf L H d) - (design θ δ a mark q).bias x =
      skew (Z d) (Z a) := by
  have hy := (sep_tri c x (x+cellOf L H d)).trans
    ((add_le_add le_rfl (sep_le (u:=d) (by abel))).trans hx)
  have he : q (x+cellOf L H d)-q x = skew (Z d) (Z a) := by
    rw [← sub_sub_sub_cancel_right _ _ (q c),hq _ hy,hq x (by linarith [norm_nonneg (Z d)]),
      short_plus hl hh hx,Z_add]
    simp only [skew,map_add]
    ring
  change ((q _).im:ℂ)*Complex.I - ((q _).im:ℂ)*Complex.I = _
  rw [← sub_mul,← Complex.ofReal_sub,← Complex.sub_im,he]
  exact Complex.ext (by simp [skew_real]) (by simp)

theorem marked_angle (hd : 0 < δ) (hw : π/2 ≤ δ*(b^2/4))
    (hm : ∀ z, sep c z ≤ b^2 → mark z = m) (hx : sep c x ≤ b^2/2) :
    angle δ mark x = if m then π/2 else 0 := by
  cases m
  · exact angle_off hd (hm _ (by linarith [sq_nonneg b]))
  · exact angle_on hd hw fun y hy => hm _ ((sep_tri c x y).trans (by linarith [sq_nonneg b]))

theorem deep (hl : 2*b^2 < L) (hh : 2*b^2 < H) (hd : 0 < δ)
    (hw : π/2 ≤ δ*(b^2/4)) (ha : 8 + ‖Z a‖ ≤ b^2/4)
    (hm : ∀ z, sep c z ≤ b^2 → mark z = m)
    (hq : m = true → ∀ z, sep c z ≤ b^2 → q z-q c = skew (Z (short (z-c))) (Z a))
    (hx : sep c x ≤ 8) : Inside a (design θ δ a mark q) m x ((b/2)^2) := by
  have he (y : Cell L H) (hy : sep x y ≤ (b/2)^2) : sep c y + ‖Z a‖ ≤ b^2/2 :=
    by linarith only [hx,hy,ha,sep_tri c x y]
  refine ⟨fun y hy => hm y (by linarith [he y hy,norm_nonneg (Z a),sq_nonneg b]),
    fun y hy d s _ => ?_,fun hg y d hy => inside_bias hl hh (hq hg) ?_⟩
  · have ho : sep c (y-cellOf L H a) ≤ b^2/2 := by
      have ht : sep y (y-cellOf L H a) ≤ ‖Z a‖ := by
        have hk := sep_le (x:=y) (y:=y-cellOf L H a) (u:=-a) (by rw [map_neg]; abel)
        rwa [Z_neg,norm_neg] at hk
      exact (sep_tri ..).trans ((add_le_add le_rfl ht).trans (he y hy))
    have hu := marked_angle hd hw hm (x:=y) (by linarith [he y hy,norm_nonneg (Z a)])
    have hv := marked_angle hd hw hm ho
    cases m <;> cases d <;> simp [design,curtains,hu,hv]
  · linarith only [hx,hy,ha,norm_nonneg (Z a),sep_tri c x y,sq_nonneg b]

end FCI.Bose.Canonical.Arc
