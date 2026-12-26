module

public import FCI.Bose.Spin.Calibrate
public import FCI.SeamFlat
public import FCI.SeamSmooth

/-!
# Diagonal twist on hard-core spin operators and local agreement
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

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

open Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

variable {S : Finset (Orb (Cell L H))} {q : ℤ} {T : Op (Orb (Cell L H))}

theorem seam_lower (x : Cell L H) (t : Twist) (i : Orb (Cell L H)) :
    Flow.pull (seamUnit x t) (boundedOp (Bose.lower i)) = wire x i.1 t • boundedOp (Bose.lower i) := by
  have he : boundedOp (Bose.lower i) * seamUnit x t =
      seamUnit x t * (wire x i.1 t • boundedOp (Bose.lower i)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro s
    rw [seam_eq]
    change Bose.lower i (diagOp _ v) s = diagOp _ (wire x i.1 t • Bose.lower i v) s
    rw [diag_apply,PiLp.smul_apply,smul_eq_mul,Bose.lower_at,Bose.lower_at]
    by_cases hi : i ∈ s
    · simp [hi]
    rw [ite_eq_right hi,ite_eq_right hi,diag_apply,phaseSum,sum_insert hi,cis_add,wire,phaseSum]
    ring
  rw [Flow.pull_apply,mul_assoc,he,← mul_assoc,(seam_unit x t).1,one_mul]

theorem seam_raise (x : Cell L H) (t : Twist) (i : Orb (Cell L H)) :
    Flow.pull (seamUnit x t) (boundedOp (Bose.raise i)) =
      conj (wire x i.1 t) • boundedOp (Bose.raise i) := by
  have h := congrArg star (seam_lower x t i)
  rw [pull_star,Motion.bAdj,Bose.lower_adj,star_smul,Motion.bAdj,Bose.lower_adj] at h
  exact h

theorem seam_body (x : Cell L H) (t : Twist) (h : Body S q T) :
    Supported S q (Flow.pull (seamUnit x t) (boundedOp T)) := by
  induction h with
  | zero =>
    change Supported _ _ (Flow.pull _ 0)
    rw [map_zero]; exact .zero _ _
  | one =>
    change Supported _ _ (Flow.pull _ 1)
    rw [seam_one]; exact .one _
  | lower hi =>
    rw [seam_lower]
    apply Supported.smul; exact Body.lower hi
  | raise hi =>
    rw [seam_raise]
    apply Supported.smul; exact Body.raise hi
  | @smul a T c _ ih =>
    change Supported _ _ (Flow.pull _ (c • boundedOp T))
    rw [map_smul]; exact ih.smul _
  | @add a T U _ _ ih ik =>
    change Supported _ _ (Flow.pull _ (boundedOp T + boundedOp U))
    rw [map_add]; exact ih.add ik
  | @comp a b T U _ _ ih ik =>
    change Supported _ _ (Flow.pull _ (boundedOp T * boundedOp U))
    rw [pull_mul (seam_unit x t)]
    exact ih.mul ik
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

open Berry
variable {f g : Config L H → ℂ}


variable {S : Finset (Orb (Cell L H))} {q : ℤ} {T : Op (Orb (Cell L H))}

omit [NeZero L] [NeZero H] in
theorem relative_wire (hw : ∀ i ∈ S, wire x i.1 t = cis s * wire y i.1 t) (h : Body S q T) :
    Flow.pull (seamUnit x t) (boundedOp T) =
      cis ((q:ℝ)*s) • Flow.pull (seamUnit y t) (boundedOp T) := by
  induction h with
  | zero =>
    change Flow.pull _ 0 = _ • Flow.pull _ 0
    rw [map_zero,map_zero,smul_zero]
  | one =>
    change Flow.pull _ 1 = _ • Flow.pull _ 1
    rw [seam_one,seam_one,Int.cast_zero,zero_mul,cis_zero,one_smul]
  | @lower i hi =>
    rw [seam_lower,seam_lower,hw i hi,Int.cast_one,one_mul,mul_smul]
  | @raise i hi =>
    rw [seam_raise,seam_raise,hw i hi,Int.cast_neg,Int.cast_one,neg_one_mul,
      cis_neg,map_mul,mul_smul]
  | @smul a T c _ ih =>
    change Flow.pull _ (c • boundedOp T) = _ • Flow.pull _ (c • boundedOp T)
    rw [map_smul,map_smul,ih,smul_comm]
  | @add a T U _ _ ih ik =>
    change Flow.pull _ (boundedOp T + boundedOp U) = _ • Flow.pull _ (boundedOp T + boundedOp U)
    rw [map_add,map_add,ih,ik,smul_add]
  | @comp a b T U _ _ ih ik =>
    change Flow.pull _ (boundedOp T * boundedOp U) = _ • Flow.pull _ (boundedOp T * boundedOp U)
    rw [pull_mul (seam_unit x t),pull_mul (seam_unit y t),ih,ik,Int.cast_add,add_mul,
      cis_add,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem seam_agree (hs : 2*(sep x y+r) < (min L H:ℕ)) (ha : Disk y r A) (t : Twist) :
    phased seamUnit y A t = phased seamUnit x A t := by
  have hw (i) (hi : i ∈ sites (inside y r)) :
      wire x i.1 t = cis (angle x y t) * wire y i.1 t :=
    wire_triangle _ _ _ _ (by linarith [(mem_filter.mp (mem_product.mp hi).1).2])
  have he := relative_wire hw (show Body _ 0 A.toLinearMap from ha)
  rw [Int.cast_zero,zero_mul,cis_zero,one_smul] at he
  exact he.symm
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

open Berry
variable {f g : Config L H → ℂ}

theorem seam_keep (x : Cell L H) (t : Twist) (ha : Disk y r A) :
    Disk y r (phased seamUnit x A t) :=
  seam_body x t (show Body (sites (inside y r)) 0 A.toLinearMap from ha)

theorem along_disk (h : Along F d t A) (hF : ∀ u, Disk x r (F u)) : Disk x r A := by
  apply (Supported.closed (sites (inside x r)) 0).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp h)
  refine Eventually.of_forall fun u => ?_
  change _ ∈ (Supported.space (sites (inside x r)) 0).restrictScalars ℝ
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hF _) (hF _))

theorem gate_disk (x : Cell L H) (d : Twist) (ha : Disk y r A) :
    Disk y r (Resolution.bracket (gate x d) A) := by
  have he := along_disk (phased_local x d 0 A) (fun t => seam_keep x t ha)
  rwa [phased,seam_zero,Flow.pull_one] at he
end

end Response

end FCI.Bose.Spin
