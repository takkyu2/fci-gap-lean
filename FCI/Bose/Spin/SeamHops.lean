module

public import FCI.Bose.Spin.Extension
public import FCI.SeamHop

/-!
# Real-space winding and current support for the spin hopping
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
open Box.Flux (lump_turn lump_miss lift_jump)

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


open Harmonic
variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

omit [NeZero L] [NeZero H] in
theorem fold_cut (R₀ : ℕ) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    fold L H t (Short.symbol R₀) (x,i) (y,j) =
      ∑ z ∈ Harmonic.ball R₀, lump L H t (-loc x+loc y-z) * Short.edge z i j := by
  rw [fold_entry]
  have he (k : Cell L H) : fibre t (Short.symbol R₀) k i j =
      ∑ z ∈ Harmonic.ball R₀, character z (momentum t k) * Short.edge z i j :=
    Short.symbol_entry R₀ i j (momentum t k)
  simp only [he,lump,char_at,sub_eq_add_neg,chi_add,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem cut_outside (R₀ : ℕ) (t : Twist) (hs : 2*(R₀:ℝ) < sep x y) (i j : Fin 2) :
    fold L H t (Short.symbol R₀) (x,i) (y,j) = 0 := by
  rw [fold_cut]
  refine sum_eq_zero (fun z hz => ?_)
  have ha : (Harmonic.radius z:ℝ) ≤ R₀ := by exact_mod_cast (in_ball ..).mp hz
  rw [lump_miss t (x := x) (y := y) (u := z) (fun he => by
    linarith [sep_le he,norm_radius z]),zero_mul]

theorem cut_wire (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    fold L H t (Short.symbol R₀) (x,i) (y,j) =
      wire x y t * fold L H 0 (Short.symbol R₀) (x,i) (y,j) := by
  rw [fold_cut,fold_cut,mul_sum]
  refine sum_congr rfl (fun z hz => ?_)
  by_cases he : cellOf L H z = y-x
  · have ha : (Harmonic.radius z:ℝ) ≤ R₀ := by exact_mod_cast (in_ball ..).mp hz
    have hh : 2*‖Z z‖ < (min L H:ℕ) := by linarith [norm_radius z]
    rw [← lift_jump he (hh.trans_le (Nat.cast_le.mpr (min_le_left ..)))
      (hh.trans_le (Nat.cast_le.mpr (min_le_right ..))),lump_turn,lump_turn]
    simp [wire,angle]
  rw [lump_miss t he,lump_miss 0 he,zero_mul,mul_zero]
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


open Harmonic
variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

def strand (T : Hopping (Cell L H)) (x : Cell L H) : EndC L H :=
  ∑ i, ∑ y, ∑ j, T (x,i) (y,j) • bilinear (x,i) (y,j)

omit [NeZero L] [NeZero H] in
theorem strands (T : Hopping (Cell L H)) :
    ∑ x, strand T x = boundedOp (Bose.hop T) := by
  apply ContinuousLinearMap.ext
  intro v
  change _ = Bose.hop T v
  simp only [Bose.hop,strand,bilinear,sum_apply,smul_apply,mul_apply_eq_comp,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Fintype.sum_prod_type]
  rfl

omit [NeZero L] [NeZero H] in
theorem wire_bilinear (x y : Cell L H) (i j : Fin 2) (t : Twist) :
    Flow.pull (seamUnit x t) (bilinear (x,i) (y,j)) =
      wire x y t • bilinear (x,i) (y,j) := by
  rw [bilinear,pull_mul (seam_unit x t),seam_lower,seam_raise]
  simp only [wire_same,map_one,one_smul,mul_smul_comm]

theorem seam_strand (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (x : Cell L H) (t : Twist) :
    phased seamUnit x (strand (fold L H 0 (Short.symbol R₀)) x) t = strand (fold L H t (Short.symbol R₀)) x := by
  simp only [strand,phased,map_sum,map_smul,wire_bilinear,cut_wire hr t,smul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => by
    rw [mul_comm]

theorem cut_disk (R₀ : ℕ) (x : Cell L H) (t : Twist) :
    Disk x (2*R₀) (strand (fold L H t (Short.symbol R₀)) x) := by
  refine Supported.sum fun i _ => Supported.sum fun y _ => Supported.sum fun j _ => ?_
  rcases le_or_gt (sep x y) (2*(R₀:ℝ)) with he|he
  · exact (bilinear_support (inside_center (by positivity) x)
      (mem_filter.mpr ⟨mem_univ y,he⟩) i j).smul _
  erw [cut_outside R₀ t he,zero_smul ℂ (bilinear (x,i) (y,j))]
  exact Supported.zero ..

theorem strand_norm {T : Hopping (Cell L H)} (hr : 0 < r) (hb : 0 ≤ b)
    (h : ∀ y i j, ‖T (x,i) (y,j)‖ ≤ decay (5*r) x y * b) :
    ‖strand T x‖ ≤ 4*volumeSum r*b := by
  have he : Series (fast L H hr) x
      (∑ _i : Fin 2, ∑ y, ∑ _j : Fin 2, decay r x y * b) (strand T x) :=
    Series.sum (fun i _ => Series.sum fun y _ => Series.sum fun j _ =>
      series_pair hr y i j (h y i j))
  refine he.norm.trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (decay_sum hr x) hb]

theorem cut_cost (p : Short.Rate) (R₀ : ℕ) (x : Cell L H) (t : Twist) :
    ‖strand (fold L H t (Short.symbol R₀)) x‖ ≤ 4*volumeSum p.r*(p.C+p.C) := by
  apply strand_norm p.pos (add_nonneg p.nn p.nn)
  intro y i j
  have hi := p.tail_bound R₀ t x y i j
  rw [fold_sub,Matrix.sub_apply] at hi
  have hh : p.tail R₀ ≤ p.C := by
    have hp := p.pos
    exact mul_le_of_le_one_left p.nn (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  rw [mul_add,add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add
    (hi.trans (mul_le_mul_of_nonneg_left hh (decay_pos ..).le)) (p.entry_bound t x y i j))
end

end Response

end FCI.Bose.Spin
