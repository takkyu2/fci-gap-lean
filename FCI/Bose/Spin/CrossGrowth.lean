module

public import FCI.Bose.Spin.Gate

/-!
# Uniform growth bound from a pair of intersecting spin currents
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)
open Box.Flux (unitHall rotation_periodic period_cell factor cover current_cost Scope scope)
open Box.Flux (act_star axis_bound Edge crossed coneCost coneBase currentPiece piece_ne current_along
    cross_decay cross_sum orbit_cross crossCost extensive extensive_one extensive_card derivative
    actual actual_eq readout size_drop coherentCost coherent_pos simultaneous simultaneous_le unit_norm)

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

variable {Δ : ℝ} (w : Filtering.Window Δ)

theorem current_cone (h : Distributed (Scale.linear L H hr) M K) (hm : 0 ≤ M)
    (hk : star K = K) (hD : 1 ≤ D) (ha : Disk x D A) (hb : Disk y D B)
    (hu : ‖A‖ ≤ ν) (hv : ‖B‖ ≤ ν) (s : ℝ) :
    let l := Radius.exponent w.κ r (volumeSum (r/2)) M
    ‖Resolution.bracket A (Flow.orbit K B s)‖ ≤
      coneCost D ν r * exp (l*√D) * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|) := by
  let l := Radius.exponent w.κ r (volumeSum (r/2)) M
  have hl : 0 < l := Radius.exponent_pos w hr _ hm
  have hn := (norm_nonneg _).trans hu
  have hd := zero_le_one.trans hD
  have hs := volumeSum_pos (r/2)
  have ht := w.pos
  dsimp only
  change _ ≤ coneCost D ν r * exp (l*√D) * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|)
  have hc := coneBase hr hD hn
  rcases le_or_gt (sep x y/2) D with hR|hR
  · refine (bracket_norm ..).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num)) ((orbit_norm hk B s).trans hv)
      (norm_nonneg _) (by positivity)).trans (hc.trans ?_))
    have hf : 0 ≤ coneCost D ν r := (by positivity : 0 ≤ 2*ν*ν).trans hc
    rw [attenuation,mul_assoc (coneCost ..),← exp_add]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity)))
    apply le_mul_of_one_le_right hf (one_le_exp_iff.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hR) hl.le]
  have hf := ha.far (x := y) (R := sep x y/2) (by rw [sep_symm y x]; linarith)
  have ho := Series.atom (d := Scale.linear L H hr) (x := y) (R := D) hd hb
  have he := h.trade w hm hk ho (hD.trans hR.le) s
  refine (hf.bracket_bound _).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  calc
    _ ≤ coneCost D ν r * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|) := by
      unfold coneCost attenuation
      rw [mul_comm ‖B‖]
      simp only [← mul_assoc]
      gcongr
    _ ≤ _ := by
      have hi : 0 ≤ coneCost D ν r := (by positivity : 0 ≤ 2*ν*ν).trans hc
      unfold attenuation
      gcongr
      exact le_mul_of_one_le_right hi (one_le_exp_iff.mpr (by positivity))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

variable {Δ : ℝ} (w : Filtering.Window Δ)

theorem current_growth (h : Distributed (Scale.linear L H hr) M K) (hm : 0 ≤ M)
    (hk : star K = K) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ))
    (hy : Localized D ν Y₁) (t : Twist) :
    Switch.Growth w.κ K (∑ x, currentPiece Y₁ t dx x) (∑ y, currentPiece Y₁ t dy y)
      (crossCost w D (196*D^2*ν) r M) := by
  let l := Radius.exponent w.κ r (volumeSum (r/2)) M
  have hl : 0 < l := Radius.exponent_pos w hr _ hm
  have ha := current_local hy hD (Or.inl rfl) t
  have hb := current_local hy hD (Or.inr rfl) t
  let J := 196*D^2*ν
  have hn : 0 ≤ J := (norm_nonneg _).trans (ha.norm 0)
  have hg : 0 ≤ coneCost D J r := (by positivity : 0 ≤ 2*J*J).trans (coneBase hr hD hn)
  intro s
  rw [orbit_cross]
  let C := coneCost D J r * exp (l*√D)^2 * exp (w.κ*√|s|)
  have hp : 0 ≤ C := by unfold C; positivity
  refine (cross_sum (show 0 < l/4 by positivity) hp _ ?_).trans_eq ?_
  swap
  · change C * rootVolume (l/4) 0 ^ 2 =
      coneCost D J r * exp (l*√D)^2 * rootVolume (l/4) 0 ^ 2 * exp (w.κ*√|s|)
    unfold C
    ring
  intro x y
  have ht := mul_nonneg (mul_nonneg hp (attenuation_pos (l/4) (rootDist 0 x)).le)
    (attenuation_pos (l/4) (rootDist 0 y)).le
  by_cases hx : currentPiece Y₁ t dx x = 0
  · simp only [hx,Resolution.bracket,zero_mul,mul_zero,sub_zero,norm_zero]
    exact ht
  by_cases hz : currentPiece Y₁ t dy y = 0
  · simp only [hz,Resolution.bracket,Flow.orbit,map_zero,zero_mul,mul_zero,sub_zero,norm_zero]
    exact ht
  have hx' := active_x (hy.disk x) hc (piece_ne hx)
  have hy' := active_y (hy.disk y) hc (piece_ne hz)
  refine (current_cone w h hm hk hD (ha.disk x) (hb.disk y) (ha.norm x) (hb.norm y) s).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cross_decay hx' hy' (zero_le_one.trans hD) hl)
      (show 0 ≤ coneCost D J r * exp (l*√D) by positivity)) (exp_pos (w.κ*√|s|)).le).trans_eq ?_
  unfold C
  ring
end

end Response

end FCI.Bose.Spin
