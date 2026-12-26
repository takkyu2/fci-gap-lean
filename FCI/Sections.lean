module

public import FCI.Capacity

/-!
# Translations of scalar one-particle sections

Half a flux step changes the character of the first cycle by a sign.
Squaring eliminates that sign. This gives unisolvence without invoking
a Riemann--Roch theorem.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} {θ : Twist} {f : ℂ → ℂ}

structure Section (L H : ℕ) (θ : Twist) (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  rule : ∀ z j, f (z+offset L H j) = twistFactor θ L H j z * f z

def shiftAmp (u z : ℂ) := Complex.exp (-(conj u)*z - ((‖u‖^2:ℝ):ℂ)/2)

def slide (u : ℂ) (f : ℂ → ℂ) (z : ℂ) := shiftAmp u z * f (z+u)

theorem amp_diff (u : ℂ) : Differentiable ℂ (shiftAmp u) := by
  unfold shiftAmp; fun_prop

theorem slide_diff (hf : Differentiable ℂ f) (u : ℂ) : Differentiable ℂ (slide u f) :=
  (amp_diff u).mul (hf.comp (differentiable_id.add_const u))

theorem slide_ne {u : ℂ} (hn : f ≠ 0) : slide u f ≠ 0 := by
  intro he
  apply hn
  funext z
  have h := congrFun he (z-u)
  rw [slide, sub_add_cancel, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem slide_rule (hf : Section L H θ f) (u z : ℂ) (j : Site) :
    slide u f (z+offset L H j) =
    Complex.exp (conj (offset L H j)*u - conj u*offset L H j) *
      twistFactor θ L H j z * slide u f z := by
  rw [slide,add_right_comm z, hf.rule, slide, shiftAmp, shiftAmp, twistFactor,
    twistFactor, offset]
  have aux (A x y p q r b : ℂ) (he : x+y = p+q+r) :
      Complex.exp x * (A * Complex.exp y * b) =
      Complex.exp p * (A * Complex.exp q) * (Complex.exp r * b) := by
    have e : Complex.exp x * Complex.exp y = Complex.exp p * Complex.exp q * Complex.exp r := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, he]
    linear_combination A*b*e
  apply aux
  ring

def halfStep (L H : ℕ) := offset L H (0,1) / (2*(L:ℂ)*H)

theorem area_winding (L H : ℕ) (j k : Site) :
    (conj (offset L H j)*offset L H k).im = π * L * H * (wedge j k:ℤ) := by
  rw [offset,offset,symplectic]
  simp only [turn,wedge]
  push_cast
  ring

theorem step_exponent (L H : ℕ) [NeZero L] [NeZero H] (j : Site) :
    conj (offset L H j)*halfStep L H - conj (halfStep L H)*offset L H j =
    (j.1:ℂ)*(π * Complex.I) := by
  have he := Complex.sub_conj (conj (offset L H j)*offset L H (0,1))
  rw [map_mul, starRingEnd_self_apply, area_winding,
    show wedge j (0,1) = j.1 by simp [wedge]] at he
  push_cast at he
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne H
  rw [halfStep, map_div₀, map_mul, map_mul, map_natCast, map_natCast, map_ofNat]
  field_simp
  linear_combination he

theorem step_rule [NeZero L] [NeZero H] (hf : Section L H θ f) (z : ℂ) (j : Site) :
    slide (halfStep L H) f (z+offset L H j) =
    (-1:ℂ)^j.1 * twistFactor θ L H j z * slide (halfStep L H) f z := by
  rw [slide_rule hf, step_exponent, Complex.exp_int_mul, Complex.exp_pi_mul_I]

end FCI.Box
