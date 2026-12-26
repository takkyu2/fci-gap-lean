module

public import FCI.Bose.Acts

/-!
# The displacement cocycle and both flux periods
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

theorem phase_flip (u v : ℂ) : halfPhase u v = Complex.exp (skew u v / 2) * halfPhase v u := by
  rw [halfPhase,halfPhase,← Complex.exp_add,skew_eq]
  have he : (conj v*u).im = -(conj u*v).im := by
    simp [Complex.mul_im]
    ring
  rw [he]
  push_cast
  congr 1
  ring

theorem transport_weyl (n : ℕ) (u v : ℂ) :
    transport n u * transport n v = Complex.exp ((n:ℂ)*(skew u v/2)) • (transport n v * transport n u) := by
  rw [transport_mul,transport_mul,phase_flip,mul_pow,Complex.exp_nat_mul,mul_smul,add_comm u]

def step (L H : ℕ) (k : Site) := 2 * fraction (2*L) H k
def pushTwist (L H : ℕ) (θ : Twist) := 2 * twistShift (2*L) H θ

theorem skew_double (u v : ℂ) : skew u (2*v) / 2 = skew u v := by
  rw [skew,skew,map_mul,map_ofNat]
  ring

variable (L H : ℕ) [NeZero L] [NeZero H]

theorem sends_step (θ : Twist) (k : Site) : Sends L H θ θ (step L H k) := by
  intro z j
  rw [step,skew_double,skew_fraction,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem skew_steps (j k : Site) :
    skew (step L H j) (step L H k) / 2 =
      (wedge j k:ℤ) * (2*(π:ℂ)*Complex.I) / ((L:ℂ)*H) := by
  rw [step,step,skew_double]
  have he (u v : ℂ) : skew (2*u) v = 2*skew u v := by
    rw [skew,skew,map_mul,map_ofNat]
    ring
  rw [he,skew_both]
  push_cast
  ring

theorem sends_shift (θ : Twist) :
    Sends L H 0 θ (pushTwist L H θ) := by
  intro z j
  rw [pushTwist,skew_double,skew_shift,seam,seam]
  have he : conj (cis (θ.1*j.1)*cis (θ.2*j.2)) =
      Complex.exp (-(((θ.1*j.1+θ.2*j.2:ℝ):ℂ)*Complex.I)) := by
    rw [← cis_add,← cis_neg,cis,Complex.ofReal_neg,neg_mul]
  rw [he]
  simp
  ring


end FCI.Bose
