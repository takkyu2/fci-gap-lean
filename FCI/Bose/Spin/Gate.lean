module

public import FCI.Bose.Spin.PairTrace
public import FCI.CoherentBound

/-!
# The hard-core seam currents are localized near the crossing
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

omit [NeZero L] [NeZero H] in
theorem occ_evaluate (i : Orb (Cell L H)) (v : Space L H) (s : Config L H) :
    bilinear i i v s = if i ∈ s then v s else 0 := by
  change Bose.raise i (Bose.lower i v) s = _
  rw [Bose.raise_lower,occ_at]

def gatePart (x : Cell L H) (d : Twist) (i : Orb (Cell L H)) :=
  -((angle x i.1 d:ℂ)*Complex.I) • bilinear i i

omit [NeZero L] [NeZero H] in
theorem gate_sum (x : Cell L H) (d : Twist) : gate x d = ∑ i, gatePart x d i := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  rw [gate,diag_apply,sum_apply]
  let f := EuclideanSpace.proj (𝕜 := ℂ) s
  change _ = f (∑ i, gatePart x d i v)
  have hf (u : Space L H) : f u = u s := rfl
  rw [map_sum]
  simp only [hf,gatePart,smul_apply,PiLp.smul_apply,smul_eq_mul,occ_evaluate,mul_ite,mul_zero,
    Fintype.sum_ite_mem,phaseSum,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_neg_distrib]

omit [NeZero L] [NeZero H] in
theorem gatePart_bound (hd : Axis d) (x : Cell L H) (i : Orb (Cell L H)) :
    ‖gatePart x d i‖ ≤ 1 := by
  rw [gatePart,norm_smul,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bilinear_bound ..)).trans (axis_bound hd x _)

theorem commute_outside (ha : Disk x D A) {i : Orb (Cell L H)} (hi : i ∉ sites (inside x D))
    (d : Twist) : Commute (gatePart x d i) A := by
  have hx : i.1 ∉ inside x D := fun h => hi (mem_product.mpr ⟨h,mem_univ _⟩)
  have ht : Supported (sites {i.1}) 0 (bilinear i i) :=
    bilinear_support (mem_singleton_self _) (mem_singleton_self _) i.2 i.2
  exact Commute.smul_left (Supported.commute ht ha
    (sites_disjoint (disjoint_singleton_left.mpr hx))) _

theorem local_gate (ha : Disk x D A) (d : Twist) :
    Resolution.bracket (gate x d) A = ∑ i ∈ sites (inside x D), Resolution.bracket (gatePart x d i) A := by
  have hi : Resolution.bracket (gate x d) A = ∑ i, Resolution.bracket (gatePart x d i) A := by
    simp only [gate_sum,Resolution.bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hi]
  exact (sum_subset (subset_univ _) (fun i _ he => sub_eq_zero.mpr (commute_outside ha he d).eq)).symm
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

theorem active (ha : Disk x D A) (hd : Resolution.bracket (gate x d) A ≠ 0) :
    ∃ y : Cell L H, sep x y ≤ D ∧ angle x y d ≠ 0 := by
  by_contra! hx
  apply hd
  rw [local_gate ha]
  refine sum_eq_zero fun i hi => ?_
  have hu := hx i.1 (mem_filter.mp (mem_product.mp hi).1).2
  simp [gatePart,hu,Resolution.bracket]

theorem active_x (ha : Disk x D A) (hD : 2*D < (min L H:ℕ)) (hd : Resolution.bracket (gate x dx) A ≠ 0) :
    Edge D x.1 := by
  obtain ⟨y,hy,he⟩ := active ha hd
  exact (crossed hD hy).1 (fun h => he (by simp [angle,dx,h]))

theorem active_y (ha : Disk x D A) (hD : 2*D < (min L H:ℕ)) (hd : Resolution.bracket (gate x dy) A ≠ 0) :
    Edge D x.2 := by
  obtain ⟨y,hy,he⟩ := active ha hd
  exact (crossed hD hy).2 (fun h => he (by simp [angle,dy,h]))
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

theorem current_local (hy : Localized D ν Y₁) (hD : 1 ≤ D) (hd : Axis d) (t : Twist) :
    Localized D (196*D^2*ν) (currentPiece Y₁ t d) := by
  refine ⟨fun x => seam_keep x t (gate_disk x d (hy.disk x)),fun x => ?_⟩
  have hn := (norm_nonneg _).trans (hy.norm x)
  refine (Flow.pull_norm (seam_unit x t) _).trans ?_
  rw [wireFlow,local_gate (hy.disk x)]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => 2*1*ν)
    (fun i _ => (bracket_norm ..).trans ?_)).trans ?_)
  · gcongr
    · exact gatePart_bound hd _ _
    · exact hy.norm x
  rw [sum_const, nsmul_eq_mul, sites, card_product, card_univ,Fintype.card_fin]
  push_cast
  calc
    _ ≤ 49*D^2*2*(2*1*ν) := by gcongr; exact inside_card x hD
    _ = _ := by ring
end

end Response

end FCI.Bose.Spin
