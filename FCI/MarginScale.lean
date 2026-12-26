module

public import FCI.CertificateRows

/-!
# Clearing the integer three-body denominator
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert
open Box Hol

def threeVec (t : ℕ) (b : Block) (z : ℕ) : ℤ :=
  total (fun a : ℕ × ℤ => a.2 * I₃ z (t+b.i) a.1) b.entries

def blockPrice (r : Row) (b : Block) (z : ℕ) (ε : ℝ) :=
  if z ≤ r.t+b.i then
    let x := (threeVec r.t b z:ℝ)
    unitScale r.t * triScale (r.t+b.i) z *
      (2 * r.ell * I₃ z (r.t+b.i) r.t * x + ((b.i.factorial:ℝ)⁻¹ + ε) * x^2)
  else 0

def rowPrice (r : Row) (z : ℕ) (ε : ℝ) :=
  acc r.blocks (fun b => blockPrice r b z ε)

def threePrice (z : ℕ) (ε : ℝ) :=
  acc rows (fun r => rowPrice r z ε)

def triInteger (r : Row) (b : Block) (z : ℕ) : ℤ :=
  let T := r.t+b.i
  if z ≤ T then
    let x := threeVec r.t b z
    let y := r.ell * fact b.i * I₃ z T r.t
    let scale := 2^(17+r.t-z) * fact r.t * (fact 9 / fact b.i) *
      (fact 17 / (fact z * fact (T-z))) * 3^(17-T)
    x * (x+2*y) * scale
  else 0

theorem threeDen_pos : (0:ℝ) < threeDen := by
  exact_mod_cast (by decide : 0 < threeDen)

theorem triDen_scale {i t z : ℕ} (hi : i ≤ 9) (ht : t+i ≤ 17) (hz : z ≤ t+i) :
    ((2^(17+t-z) * fact t * (fact 9 / fact i) *
      (fact 17 / (fact z * fact (t+i-z))) * 3^(17-(t+i)) : ℕ):ℝ) =
      (threeDen:ℝ) * unitScale t * triScale (t+i) z / i.factorial := by
  have hz' := (Nat.factorial_mul_factorial_dvd_factorial hz).trans
    (Nat.factorial_dvd_factorial ht)
  have he : (2:ℝ)^(17+t-z) * 2^z = 2^17 * 2^t := by
    rw [← pow_add,Nat.sub_add_cancel (by omega),pow_add]
  have hv : (3:ℝ)^(17-(t+i)) * 3^(t+i) = 3^17 := by
    rw [← pow_add,Nat.sub_add_cancel ht]
  have hd := den_pos
  have fac (j : ℕ) : (j.factorial:ℝ) ≠ 0 := by positivity
  unfold threeDen unitScale triScale
  simp only [fact_eq,Nat.cast_mul]
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial hi),Nat.cast_div_charZero hz']
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  have he' := (eq_div_iff (by positivity : (2:ℝ)^z ≠ 0)).mpr he
  rw [← hv,he']
  generalize ((9:ℕ).factorial:ℝ) = A
  generalize ((17:ℕ).factorial:ℝ) = B
  field_simp [fac]

theorem triInteger_eq {r : Row} (hr : Good r) {b : Block} (hb : b ∈ r.blocks) (z : ℕ) :
    (triInteger r b z:ℝ) = (threeDen:ℝ)*blockPrice r b z 0 := by
  have hi := hr.sizes b hb
  have ht := hr.bound
  simp only [triInteger,blockPrice]
  split
  · rename_i hz
    simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
    rw [triDen_scale hi (by omega) hz,fact_eq]
    have h : (b.i.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · simp

def target (z : ℕ) : ℤ :=
  (if z%2 = 0 then (3:ℤ) else -3) * (3*z-1 : ℕ) * (threeDen / 2^(z+1))

theorem target_eq {z : ℕ} (hl : 1 ≤ z) (hu : z ≤ 17) :
    (target z:ℝ) = (threeDen:ℝ) * signedCoeff z := by
  have hd : 2^(z+1) ∣ threeDen := (pow_dvd_pow (2:ℕ) (show z+1 ≤ 18 by omega)).trans
    (by decide)
  have hs : 1 ≤ 3*z := by omega
  have hi : (2:ℤ)^(z+1) ∣ (threeDen:ℤ) := by exact_mod_cast hd
  rw [target,Int.cast_mul,Int.cast_mul,Int.cast_div_charZero hi,Int.cast_natCast,
    Int.cast_natCast,Nat.cast_sub hs,Int.cast_pow,signedCoeff,div_pow,neg_one_pow_eq_ite,
    pow_succ]
  simp only [Nat.even_iff]
  push_cast
  split <;> norm_num only [Int.cast_ofNat,Int.cast_neg] <;> ring

theorem margin_eq {z : ℕ} (hl : 1 ≤ z) (hu : z ≤ 17) :
    (margin rows z:ℝ) = (threeDen:ℝ) * (signedCoeff z - threePrice z 0) := by
  change ((target z - total (fun r : Row => total (fun b => triInteger r b z)
    r.blocks) rows : ℤ):ℝ) = _
  rw [Int.cast_sub,acc_cast,target_eq hl hu,threePrice,mul_sub,acc_left]
  congr 1
  refine acc_congr fun r hr => ?_
  rw [acc_cast,rowPrice,acc_left]
  exact acc_congr fun _ hb => triInteger_eq (good hr) hb z

end FCI.Cert
