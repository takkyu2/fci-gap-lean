module

public import FCI.DualFrame

/-!
# Projector curvature in a general smooth frame

Use the actual physical orthogonal projector P. The gauge-dependent connection
is computed with the dual frame and its exterior derivative recovers the trace
of the curvature. The identity is pointwise in both twist parameters.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Matrix
namespace FCI.Berry
open Box

variable {U V : Type*} [Fintype U]

variable [Fintype V] [DecidableEq V]

def connection (Y : Twist → Matrix U V ℂ) (d t : Twist) : ℂ :=
  (dual Y t * D d Y t).trace

namespace Frame
variable {Y : Twist → Matrix U V ℂ} (h : Frame Y)
include h

theorem smooth_conn (d : Twist) : ContDiff ℝ ∞ (connection Y d) :=
  (h.smooth_dual.mul (h.smooth.deriv d)).tr

theorem dconn (d e t : Twist) : dir d (connection Y e) t =
    (D d (dual Y) t * D e Y t).trace + (dual Y t * D d (D e Y) t).trace := by
  unfold connection
  rw [deriv_tr (h.smooth_dual.mul (h.smooth.deriv e)),
    D_mul h.smooth_dual (h.smooth.deriv e),trace_add]

theorem dleft (d t : Twist) :
    D d (dual Y) t * Y t = -(dual Y t * D d Y t) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D_mul h.smooth_dual h.smooth,funext h.left]
  ext i j : 1
  simp [D]

theorem dproj_left (d t : Twist) :
    D d (proj Y) t * Y t = D d Y t - proj Y t * D d Y t := by
  rw [eq_sub_iff_add_eq,← D_mul h.smooth_proj h.smooth,funext h.proj_left]

theorem dright_proj (d t : Twist) :
    dual Y t * D d (proj Y) t = D d (dual Y) t - D d (dual Y) t * proj Y t := by
  rw [eq_sub_iff_add_eq,add_comm,← D_mul h.smooth_dual h.smooth_proj,funext h.right_proj]

theorem off (d t : Twist) :
    dual Y t * D d (proj Y) t * proj Y t = 0 := by
  rw [h.dright_proj,Matrix.sub_mul,Matrix.mul_assoc,h.idem,sub_self]

theorem tr_product (d e t : Twist) :
    (proj Y t * (D d (proj Y) t * D e (proj Y) t)).trace =
    (D d (dual Y) t * D e Y t).trace +
    ((dual Y t * D d Y t) * (dual Y t * D e Y t)).trace := by
  let P := proj Y
  let Z := dual Y
  change (Y t * Z t * (D d P t * D e P t)).trace = _
  rw [Matrix.mul_assoc,trace_mul_comm (Y t),← Matrix.mul_assoc (Z t),
    Matrix.mul_assoc _ (D e P t),h.dproj_left,Matrix.mul_sub,
    ← Matrix.mul_assoc _ (P t),h.off,Matrix.zero_mul,sub_zero,h.dright_proj,
    Matrix.sub_mul]
  have hs : D d (dual Y) t * proj Y t =
      -(dual Y t * D d Y t) * dual Y t := by
    rw [proj,← Matrix.mul_assoc,h.dleft]
  rw [hs,Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add,Matrix.mul_assoc _ (dual Y t),
    trace_add]

theorem curl (t : Twist) : curvature (proj Y) t =
    dir dx (connection Y dy) t - dir dy (connection Y dx) t := by
  rw [curvature,Matrix.mul_sub,trace_sub,h.tr_product,h.tr_product,
    trace_mul_comm (dual Y t * D dx Y t) (dual Y t * D dy Y t),
    h.dconn,h.dconn,mixed h.smooth dx dy]
  abel

end Frame
end FCI.Berry
