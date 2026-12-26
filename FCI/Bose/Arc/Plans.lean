module

public import FCI.Bose.Arc.Control
public import FCI.Bose.Arc.Tracks

/-!
# Admissible compensators and the interior of a moving or stationary patch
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

def phaseAt (a : Site) (q : Cell L H → ℂ) (s : ℝ) (x : Cell L H) :=
  Complex.exp (s * (q x - skew (Z (loc x)) (Z a)))

theorem skew_real (x y : ℂ) : (skew x y).re = 0 := by rw [skew_eq]; simp

omit [NeZero L] [NeZero H] in
theorem phase_unit {q : Cell L H → ℂ} (h : ∀ x, (q x).re = 0)
    (a : Site) (s : ℝ) (x : Cell L H) : ‖phaseAt a q s x‖ = 1 := by
  simp [phaseAt,Complex.norm_exp,Complex.mul_re,h,skew_real]

structure Plan (L H : ℕ) where
  t : Twist
  bias : Cell L H → ℂ
  mask : Bool → ℝ → Mask L H
  mark : Cell L H → Bool

variable (p : Plan L H)

def Plan.light (a : Site) (s : ℝ) : Gauge L H := fun i => phaseAt a p.bias s i.1

def Plan.full (a : Site) (s : ℝ) :=
  phaseMat (p.light a s) * shift L H p.t (s * pos a)

def Plan.basis (a : Site) (s : ℝ) (b : Bool) : Mono L H :=
  if b then p.full a s else Bose.plane L H p.t

def Plan.block (a : Site) (s : ℝ) (b : Bool) := cut (p.mask b s) * p.basis a s b

def Plan.frame (a : Site) (s : ℝ) :=
  stack (p.block a s false) (p.block a s true)

def Plan.dual (a : Site) (s : ℝ) := inverse p.t (p.frame a s)

def Plan.pure (a : Site) (s : ℝ) (m : Bool) : Lift L H :=
  if m then stack 0 (p.full a s) else stack (Bose.plane L H p.t) 0

omit [NeZero L] [NeZero H] in
theorem Plan.frame_eq (a : Site) (s : ℝ) : p.frame a s =
    layers p.t (p.mask false s) (p.mask true s) (s * pos a) (p.light a s) := by
  have he (g : Gauge L H) (q : Mask L H) : cut q * phaseMat g = phaseMat g * cut q := by
    rw [cut,phaseMat,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm ..)
  simp only [frame,block,basis,Bool.false_eq_true,↓reduceIte,full,← Matrix.mul_assoc,he,layers]

structure Safe (a : Site) (p : Plan L H) (B : ℝ) : Prop where
  nn : 0 ≤ B
  bias : ∀ x, ‖p.bias x‖ ≤ B
  imag : ∀ x, (p.bias x).re = 0
  unit : ∀ b s, s ∈ Set.Icc (0:ℝ) 1 → ∀ x, |p.mask b s x| ≤ 1
  lip : ∀ b s t, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    ∀ x, |p.mask b s x - p.mask b t x| ≤ 2 * |s-t|
  line : ∀ s, s ∈ Set.Icc (0:ℝ) 1 → Assured p.t (p.frame a s)
  flat : ∀ s, s ∈ Set.Icc (0:ℝ) 1 → ∀ m, Assured p.t (p.pure a s m)

structure Inside (a : Site) (p : Plan L H) (m : Bool) (c : Cell L H) (l : ℝ) : Prop where
  route : ∀ x, sep c x ≤ l → p.mark x = m
  exactMask : ∀ x, sep c x ≤ l → ∀ b s, s ∈ Set.Icc (0:ℝ) 1 →
    p.mask b s x = if b = m then 1 else 0
  slope : m = true → ∀ (x : Cell L H) (d : Site), sep c x + ‖Z d‖ ≤ l →
    p.bias (x+cellOf L H d) - p.bias x = skew (Z d) (Z a)

variable {p}

omit [NeZero L] [NeZero H] in
theorem Safe.light (h : Safe a p B) (s : ℝ) (i : Index L H) : ‖p.light a s i‖ = 1 :=
  phase_unit h.imag _ _ _

structure View (a : Site) (m : Bool) (R : ℝ) where
  L : ℕ
  H : ℕ
  [nl : NeZero L]
  [nh : NeZero H]
  p : Plan L H
  B : ℝ
  safe : Safe a p B
  c : Cell L H
  l : ℝ
  fits : Inside a p m c l
  time : Bool → ℝ
  tick : ∀ i, time i ∈ Set.Icc (0:ℝ) 1
  z : ℂ
  disk : ‖z‖ ≤ R

attribute [instance] View.nl View.nh

instance : Windows (View a m R) where
  nx := View.L
  ny := View.H
  xpos := View.nl
  ypos := View.nh
  center := View.c
  width := View.l
  speed := fun v => (1+v.B)*|v.time true-v.time false|
  speed_nn := fun v => mul_nonneg (add_nonneg zero_le_one v.safe.nn) (abs_nonneg _)

end FCI.Bose.Canonical.Arc
