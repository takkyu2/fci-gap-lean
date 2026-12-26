module

public import FCI.Bose.Arc.Gauged

/-!
# Layerwise analysis and synthesis blocks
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

def subLift (X : Lift L H) (b : Bool) : Mono L H := Matrix.of fun i => X (b,i)

def subDrop (D : Drop L H) (b : Bool) : Mono L H := Matrix.of fun i j => D i (b,j)

def tileMat (X : Mat L H) (b d : Bool) : Mono L H :=
  Matrix.of fun i j => X (b,i) (d,j)

omit [NeZero L] [NeZero H] in
theorem metric_split (t : Twist) (X : Lift L H) :
    metric t X = ((subLift X false)ᴴ * subLift X false +
      (subLift X true)ᴴ * subLift X true) + (1-Bose.plane L H t) := by
  rw [metric]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

omit [NeZero L] [NeZero H] in
theorem inverse_split (t : Twist) (X : Lift L H) (b : Bool) :
    subDrop (inverse t X) b = (metric t X)⁻¹ * (subLift X b)ᴴ := rfl

omit [NeZero L] [NeZero H] in
theorem lift_drop (X : Lift L H) (D : Drop L H) (b d : Bool) :
    tileMat (X*D) b d = subLift X b * subDrop D d := rfl

omit [NeZero L] [NeZero H] in
theorem frame_split (p : Plan L H) (a : Site) (s : ℝ) (b : Bool) :
    subLift (p.frame a s) b = p.block a s b := by cases b <;> rfl

omit [NeZero L] [NeZero H] in
theorem pure_split (p : Plan L H) (a : Site) (s : ℝ) (m b : Bool) :
    subLift (p.pure a s m) b = if b=m then p.basis a s b else 0 := by
  cases m <;> cases b <;> rfl

theorem inside_eq {c : Cell L H} {l : ℝ} (h : Inside a p m c l)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (b : Bool) (i j : Index L H) (he : sep c i.1 ≤ l) :
    subLift (p.frame a s) b i j = subLift (p.pure a s m) b i j := by
  rw [frame_split,pure_split,Plan.block,cut,diagonal_mul,h.exactMask _ he b _ hs]
  split <;> simp

omit [NeZero L] [NeZero H] in
theorem projection_test {P : Mono L H} (h : Inverts t X D)
    (b : Bool) (he : subLift X (!b) = 0) (hp : Pᴴ = P) (hP : P * subLift X b = subLift X b)
    (hu : ∃ T : Mono L H, subLift X b * T = P) :
    subLift X b * subDrop D b = P := by
  let Q := subLift X b * subDrop D b
  have hh : Qᴴ = Q := congrArg (fun Y => tileMat Y b b) h.herm
  have hq : P * Q = Q := by unfold Q; rw [← Matrix.mul_assoc,hP]
  have ht : D * X = subDrop D b * subLift X b := by
    have hx : D*X = subDrop D false * subLift X false + subDrop D true * subLift X true := by
      ext i j : 1
      rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
      rfl
    cases b
    · change subLift X true = 0 at he
      rw [hx,he,Matrix.mul_zero,add_zero]
    · change subLift X false = 0 at he
      rw [hx,he,Matrix.mul_zero,zero_add]
  have hk : subLift X b * Bose.plane L H t = subLift X b :=
    congrArg (fun Y => subLift Y b) h.lo
  have hb : Q * subLift X b = subLift X b := by
    unfold Q
    rw [Matrix.mul_assoc,← ht,h.retract,hk]
  obtain ⟨T,hT⟩ := hu
  have hg : Q * P = P := by rw [← hT,← Matrix.mul_assoc,hb]
  have hv := congrArg Matrix.conjTranspose hq
  rw [conjTranspose_mul,hp,hh,hg] at hv
  exact hv.symm

omit [NeZero L] [NeZero H] in
theorem phase_left {g : Gauge L H} (hg : ∀ i, ‖g i‖ = 1) :
    (phaseMat g)ᴴ * phaseMat g = 1 := by
  rw [phaseMat,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  exact (show conj (g i) * g i = 1 by
    rw [← Complex.inv_eq_conj (hg i),inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hg];norm_num))])

end FCI.Bose.Canonical.Arc
