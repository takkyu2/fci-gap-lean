module

public import FCI.Bose.Arc.Subblocks

/-!
# Identification of the reference projection without a derivative of the inverse
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}
variable {X : Lift L H} {D : Drop L H} {b' : Bool}

def Plan.shield (p : Plan L H) (a : Site) (s : ℝ) (m : Bool) :=
  if m then p.wrapMat a s (Bose.plane L H) else Bose.plane L H p.t

theorem Plan.shield_adj (p : Plan L H) (a : Site) (s : ℝ) (m : Bool) :
    (p.shield a s m)ᴴ = p.shield a s m := by
  rw [shield]
  split
  · rw [wrapMat,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      (plane_proj _).symm,Matrix.mul_assoc]
  · exact (plane_proj _).symm

theorem Safe.shield (h : Safe a p B) (s : ℝ) (m : Bool) :
    p.shield a s m * p.basis a s m = p.basis a s m := by
  cases m
  · exact (plane_proj _).idem
  change (phaseMat _ * Bose.plane L H (Motion.angle L H p.t (s*Z a)) * (phaseMat _)ᴴ) *
    (phaseMat _ * shift L H p.t (s*pos a)) = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (phaseMat _),phase_left (h.light s),
    Matrix.mul_one,Matrix.mul_assoc,shift_left (torus_sends p.t a s)]
  rfl

theorem Plan.shield_range (p : Plan L H) (a : Site) (s : ℝ) (m : Bool) :
    ∃ T : Mono L H, p.basis a s m * T = p.shield a s m := by
  cases m
  · exact ⟨1,Matrix.mul_one _⟩
  let t := Motion.angle L H p.t (s*Z a)
  have he := shift_inverse (reverse_sends (torus_sends (L:=L) (H:=H) p.t a s))
  rw [neg_neg] at he
  refine ⟨shift L H t (-(s*pos a)) * (phaseMat (p.light a s))ᴴ,?_⟩
  change phaseMat (p.light a s) * shift L H p.t (s*pos a) * _ = _
  unfold t
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (phaseMat _) _ (shift _ _ _ _),he]
  rfl

theorem Safe.ref_block (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (m b d : Bool) :
    subLift (p.pure a s m) b * subDrop (inverse p.t (p.pure a s m)) d =
      if b=m ∧ d=m then p.shield a s m else 0 := by
  by_cases e : b=m
  · subst b
    by_cases f : d=m
    · subst d
      rw [ite_eq_left (And.intro rfl rfl)]
      apply projection_test (h.flat _ hs m).recover m _ (p.shield_adj a s m)
      · rw [pure_split,ite_eq_left rfl]; exact h.shield s m
      · rw [pure_split,ite_eq_left rfl]; exact p.shield_range a s m
      · rw [pure_split,ite_eq_right (by cases m <;> decide)]
    rw [ite_eq_right (fun k => f k.2),inverse_split,pure_split _ _ _ m d,ite_eq_right f,
      conjTranspose_zero,Matrix.mul_zero,Matrix.mul_zero]
  rw [ite_eq_right (fun k => e k.1),pure_split,ite_eq_right e,Matrix.zero_mul]

end FCI.Bose.Canonical.Arc
