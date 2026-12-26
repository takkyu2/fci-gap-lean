module

public import FCI.Acts

/-!
# Fractional translations and the two primitive cycles of twist space
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

def skew (u v : ℂ) := conj u*v - conj v*u

theorem skew_eq (u v : ℂ) :
    skew u v = ((2*(conj u*v).im:ℝ):ℂ) * Complex.I := by
  have h := Complex.sub_conj (conj u*v)
  rw [map_mul,starRingEnd_self_apply,mul_comm u] at h
  exact h

theorem skew_offset (L H : ℕ) (j k : Site) :
    skew (offset L H j) (offset L H k) =
      (wedge j k:ℤ) * (2*(π:ℂ)*Complex.I) * ((L:ℂ)*H) := by
  rw [skew_eq,area_winding]
  push_cast
  ring

theorem skew_smul (u v : ℂ) (a : ℝ) :
    skew u ((a:ℂ)*v) = a*skew u v := by
  rw [skew,skew,map_mul,Complex.conj_ofReal]
  ring

theorem skew_sub (u v w : ℂ) :
    skew u (v-w) = skew u v - skew u w := by
  simp only [skew,map_sub]
  ring

theorem phase_flip (u v : ℂ) : areaPhase u v = Complex.exp (skew u v) * areaPhase v u := by
  rw [areaPhase,areaPhase,← Complex.exp_add,skew_eq]
  have he : (conj v*u).im = -(conj u*v).im := by
    simp [Complex.mul_im]
    ring
  rw [he]
  push_cast
  congr 1
  ring

theorem move_weyl (n : ℕ) (u v : ℂ) :
    move n u * move n v = Complex.exp ((n:ℂ)*skew u v) • (move n v * move n u) := by
  rw [move_mul,move_mul,phase_flip,mul_pow,Complex.exp_nat_mul,mul_smul,add_comm u]

def fraction (L H : ℕ) (k : Site) := offset L H k / ((L:ℂ)*H)

def twistShift (L H : ℕ) (θ : Twist) :=
  (((θ.2:ℂ)*offset L H (1,0))-((θ.1:ℂ)*offset L H (0,1))) / (2*π*((L:ℂ)*H))

variable (L H : ℕ) [NeZero L] [NeZero H]

theorem flux_ne : (L:ℂ)*H ≠ 0 :=
  mul_ne_zero (by exact_mod_cast NeZero.ne L) (by exact_mod_cast NeZero.ne H)

theorem skew_fraction (j k : Site) :
    skew (offset L H j) (fraction L H k) = (wedge j k:ℤ) * (2*(π:ℂ)*Complex.I) := by
  have hh := skew_offset L H j k
  rw [fraction,skew,map_div₀,map_mul,map_natCast,map_natCast]
  rw [← mul_div_assoc,div_mul_eq_mul_div,← sub_div,div_eq_iff (flux_ne L H)]
  exact hh

theorem sends_fraction (θ : Twist) (k : Site) :
    Sends L H θ θ (fraction L H k) := by
  intro z j
  rw [← skew, skew_fraction, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem skew_both (j k : Site) :
    skew (fraction L H j) (fraction L H k) =
      (wedge j k:ℤ) * (2*(π:ℂ)*Complex.I) / ((L:ℂ)*H) := by
  rw [← skew_fraction L H j k]
  have he (u v : ℂ) : skew (u / ((L:ℂ)*H)) v = skew u v / ((L:ℂ)*H) := by
    rw [skew,skew,map_div₀,map_mul,map_natCast,map_natCast]
    ring
  exact he _ _

theorem skew_shift (θ : Twist) (j : Site) :
    skew (offset L H j) (twistShift L H θ) =
      -(((θ.1*j.1+θ.2*j.2:ℝ):ℂ)*Complex.I) := by
  have h : (2*(π:ℂ)*((L:ℂ)*H)) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) (flux_ne L H)
  have he (u v : ℂ) : skew u (v / (2*π*((L:ℂ)*H))) = skew u v / (2*π*((L:ℂ)*H)) := by
    rw [skew,skew,map_div₀,map_mul,map_mul,map_mul,map_natCast,map_natCast,map_ofNat,Complex.conj_ofReal]
    ring
  rw [twistShift,he,skew_sub,skew_smul,skew_smul,skew_offset,skew_offset,
    div_eq_iff h]
  simp only [wedge]
  push_cast
  ring

theorem sends_shift (θ : Twist) :
    Sends L H 0 θ (twistShift L H θ) := by
  intro z j
  rw [← skew,skew_shift,twistFactor,twistFactor]
  have he : conj (cis (θ.1*j.1)*cis (θ.2*j.2)) =
      Complex.exp (-(((θ.1*j.1+θ.2*j.2:ℝ):ℂ)*Complex.I)) := by
    rw [← cis_add,← cis_neg,cis,Complex.ofReal_neg,neg_mul]
  rw [he]
  simp
  ring

end FCI.Box
