module

public import FCI.FluxVariation

/-!
# The derivative after shifting the background twist
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}

abbrev Field (L H : ℕ) := Twist → EndC L H

def Along {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : Twist → Z)
    (d t : Twist) (X : Z) : Prop := HasDerivAt (fun s : ℝ => f (t+s • d)) X 0

theorem Along.move {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Twist → Z}
    {v : Z} (h : Along f d (t+s • d) v) :
    HasDerivAt (fun u : ℝ => f (t+u • d)) v s := by
  have he : HasDerivAt (fun u : ℝ => f (t+s • d+u • d)) v (s-s) := by rwa [sub_self]
  simpa only [Function.comp_def,add_assoc,← add_smul,add_sub_cancel,one_smul] using!
    he.scomp (h := fun u : ℝ => u-s) s ((hasDerivAt_id' s).sub_const s)

omit [NeZero L] [NeZero H] in
theorem trace_along {F J : Field L H} (hf : Along F d t X)
    (hj : Along J d t (bracket G (J t))) :
    Along (fun t => tr3 (F t * J t)) d t (tr3 ((X-bracket G (F t))*J t)) := by
  have hi : tr3 ((X-bracket G (F t))*J t) =
      tr3 (X*J t + F t * bracket G (J t)) := by
    rw [sub_mul,map_sub,trace_move,bracket_flip (J t)]
    erw [mul_neg (F t) (bracket G (J t)),map_neg,sub_neg_eq_add,map_add]
  rw [hi]
  unfold Along at *
  have h := hf.mul hj
  simp only [zero_smul,add_zero] at h
  exact (tr3.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

theorem background (hg : Gap V K c η δ) (ht : finrank ℂ V = 3)
    (hv : Variation K V.starProjection A X)
    (hs : star G = -G) (hb : Disk x (R/16) B) (ha : Distant x R (A+adjointAction K G))
    (h : Reach K δ R ε n) (he : (1:ℝ)/4^n ≤ ε) :
    ‖tr3 ((X-bracket G V.starProjection)*B)‖ ≤
      (2*(4/δ+n*duration δ)*‖A+adjointAction K G‖*‖B‖)*ε :=
  distant_trace hg ht (hv.subtract (projection_sq V) (proj_star V) hg.self hg.comm hs) hb ha h he

end Flux
end FCI.Box
