module

public import FCI.OverlapError
public import FCI.Fold
public import FCI.DampedSquare

/-!
# Normalized jets and two-body amplitudes
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} (t : Deformation)

theorem env_cont : Continuous envelopeAt := by unfold envelopeAt; fun_prop

theorem env_four (x : ℂ) : envelopeAt x ^ 4 = exp (-2*‖x‖^2) := by
  rw [envelopeAt,← exp_nat_mul]
  push_cast
  ring_nf

theorem intensity_four (x : ℂ) :
    (intensity none x:ℂ) = ((2/π:ℝ):ℂ) * (envelopeAt x:ℂ)^4 := by
  rw [← Complex.ofReal_pow,env_four,intensity,Complex.ofReal_mul]

theorem slide_move {f : ℂ → ℂ} (hf : Section L H t f) (x : ℂ) (j : Site) :
    slide (x+periods L H j) f = fun z => windPhase L H t j x * slide x f z := by
  funext z
  have he : f (z+x+periods L H j) = twistFactor t L H j (z+x) * f (z+x) := hf.rule ..
  have ht : twistFactor t L H j (z+x) =
      twistFactor t L H j x * Complex.exp (conj (periods L H j)*z) := by
    rw [twistFactor,twistFactor,mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add,periods_pos]
    congr 2
    ring
  simp only [slide,← add_assoc,he,ht,shiftAmp_eq,map_add,windPhase]
  have hp : Complex.exp (-(conj x+conj (periods L H j))*z) *
      Complex.exp (conj (periods L H j)*z) = Complex.exp (-conj x*z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← hp]
  have hn := Complex.ofReal_ne_zero.mpr (env_pos x).ne'
  field_simp

theorem basisJet_move (x : ℂ) (n : ℕ) (i : Index L H) (j : Site) :
    basisJet t (x+periods L H j) n i = windPhase L H t j x * basisJet t x n i := by
  rw [basisJet,slide_move t (basis_section t i),iteratedDeriv_const_mul _
    (slide_diff (basis_diff t i) x).contDiff.contDiffAt,basisJet]

theorem overlap_move (x y : ℂ) (n k : ℕ) (j : Site) :
    overlapJet L H t x (y+periods L H j) n k =
      conj (windPhase L H t j y) * overlapJet L H t x y n k := by
  simp only [overlapJet,basisJet_move,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem slide_base (f : ℂ → ℂ) (x : ℂ) : slide x f 0 = (envelopeAt x:ℂ) * f x := by
  simp [slide,shiftAmp_eq]

theorem slide_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℂ) :
    deriv (slide x f) 0 = (envelopeAt x:ℂ) * (deriv f x - conj x * f x) := by
  have ha := (((hasDerivAt_id' (0:ℂ)).const_mul (-conj x)).cexp.const_mul (envelopeAt x:ℂ))
  have hb := (hf (0+x)).hasDerivAt.comp (0:ℂ) ((hasDerivAt_id' 0).add_const x)
  have he : slide x f = (fun z => (envelopeAt x:ℂ) * Complex.exp (-conj x * z)) *
      (fun z => f (z+x)) := by funext z; rw [slide,shiftAmp_eq]; rfl
  simp only [Function.comp_def] at hb
  rw [he,(ha.mul hb).deriv]
  simp only [mul_zero,Complex.exp_zero,mul_one,zero_add]
  ring

theorem basisJet_zero (x : ℂ) (i : Index L H) :
    basisJet t x 0 i = (envelopeAt x:ℂ) * basisRow t i x := by
  rw [basisJet,iteratedDeriv_zero,slide_base]

theorem basisJet_one (x : ℂ) (i : Index L H) :
    basisJet t x 1 i = (envelopeAt x:ℂ) *
      (deriv (basisRow t i) x - conj x * basisRow t i x) := by
  rw [basisJet,iteratedDeriv_one,slide_one (basis_diff t i)]

def bn (v : Space L H) (x : ℂ) := (envelopeAt x:ℂ)^2 • bx L H t x v

theorem bn_cont (v : Space L H) : Continuous (bn t v) :=
  ((Complex.continuous_ofReal.comp env_cont).pow 2).smul (bx_diff t v).continuous

theorem bn_move (v : Space L H) (x : ℂ) (j : Site) :
    bn t v (x+periods L H j) = windPhase L H t j x ^ 2 • bn t v x := by
  rw [bn,bx_shift,bn,← mul_smul,← mul_smul,← mul_pow,← mul_pow,windPhase,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (env_pos x).ne')]

theorem bn_density (v : Space L H) (x : ℂ) : ‖bn t v x‖^2 = mDensity t v x := by
  rw [bn,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    mul_pow,← pow_mul,show 2*2=4 by decide,env_four]
  rfl

theorem bn_bounded [NeZero L] [NeZero H] (v : Space L H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖bn t v z‖ ≤ M := by
  apply periodic_bound L H (bn_cont t v).norm
  intro z j
  rw [bn_move,norm_smul,norm_pow,wind_norm,one_pow,one_mul]

end FCI.Box
