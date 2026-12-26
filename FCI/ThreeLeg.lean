module

public import FCI.CenterMass
public import FCI.ExchangeIntegral

/-!
# Pair and spectator in independently translated coordinates
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock

abbrev Cloud (L H : ℕ) := IntegralSpace L H (Space L H)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem pack_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L H : ℕ) {f : ℂ → ℂ → E}
    (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) {a : ℂ} {g : ℂ → E}
    (hg : Continuous g) (he : ∀ x, HasDerivAt (fun s => f s x) (g x) a) :
    HasDerivAt (fun z => pack L H (f z)) (pack L H g) a := by
  have hu : (fun x => iteratedDeriv 1 (fun z => f z x) a) = g := by
    funext x
    rw [iteratedDeriv_one,(he x).deriv]
  have h := pack_iter L H hc hd 1 a (by rw [hu]; exact hg)
  rw [hu,iteratedDeriv_one] at h
  exact h ▸ (pack_diff L H hc hd a).hasDerivAt

theorem mode_clm (n : ℕ) :
    Differentiable ℂ (fun z => LinearMap.toContinuousLinearMap (mModes L H t z n)) :=
  fun z => (Jets.derivative_mode (mRow_diff t) n z).differentiableAt

theorem dyn_cont {X : Type*} [TopologicalSpace X] (n : ℕ)
    {f : X → ℂ} {g : X → Space L H} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => mModes L H t (f x) n (g x)) :=
  (((mode_clm t n (L := L) (H := H)).continuous.comp hf).clm_apply hg)

theorem dyn_diff (n : ℕ) {f : ℂ → ℂ} {g : ℂ → Space L H} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) : Differentiable ℂ (fun x => mModes L H t (f x) n (g x)) :=
  (((mode_clm t n (L := L) (H := H)).comp hf).clm_apply hg)

def tri (s a x : ℂ) := (shiftAmp x s ^ 2 * shiftAmp x a) •
  mModes L H t (x+a) 0 (bx L H t (x+s) v)

def triD (s a x : ℂ) := (shiftAmp x s ^ 2 * shiftAmp x a) •
  (mModes L H t (x+a) 1 (bx L H t (x+s) v) - conj x • mModes L H t (x+a) 0 (bx L H t (x+s) v))

def triVec (s a : ℂ) := pack L H (tri t v s a)
def triVel (s a : ℂ) := pack L H (triD t v s a)

theorem amp_joint : Continuous (Function.uncurry shiftAmp) := by
  change Continuous (fun p : ℂ × ℂ => shiftAmp p.1 p.2)
  unfold shiftAmp
  fun_prop

theorem tri_cont (s a : ℂ) : Continuous (tri t v s a) :=
  ((show Continuous (fun x => shiftAmp x s ^ 2 * shiftAmp x a) by
    unfold shiftAmp; fun_prop).smul (dyn_cont t 0 (continuous_id.add_const a)
      ((bx_diff t v).continuous.comp (continuous_id.add_const s))))

theorem triD_cont (s a : ℂ) : Continuous (triD t v s a) := by
  have h (n : ℕ) := dyn_cont t n (continuous_id.add_const a)
    ((bx_diff t v).continuous.comp (continuous_id.add_const s))
  exact (show Continuous (fun x => shiftAmp x s ^ 2 * shiftAmp x a) by
    unfold shiftAmp; fun_prop).smul ((h 1).sub (continuous_star.smul (h 0)))

theorem tri_deriv (s a x : ℂ) :
    HasDerivAt (fun z => tri t v s z x) (triD t v s a x) a := by
  have ha : HasDerivAt (shiftAmp x) (shiftAmp x a * -conj x) a := by
    have h := ((((hasDerivAt_id' a).const_mul (-conj x)).sub_const
      (((‖x‖^2:ℝ):ℂ)/2)).cexp)
    simpa only [mul_one] using! h
  let w := bx L H t (x+s) v
  have hh : HasDerivAt (fun z => mModes L H t (x+z) 0 w) (mModes L H t (x+a) 1 w) a := by
    simpa only [one_smul] using! (Jets.single (mRow_diff t) 0 w (x+a)).scomp a
      ((hasDerivAt_id' a).const_add x)
  convert! ((ha.const_mul (shiftAmp x s ^ 2)).smul hh) using 1
  unfold triD w
  module

theorem triVec_deriv (s a : ℂ) : HasDerivAt (triVec t v s) (triVel t v s a) a := by
  apply pack_derivative L H _ (fun x z => (tri_deriv t v s z x).differentiableAt)
    (triD_cont t v s a) (tri_deriv t v s a)
  change Continuous (fun p : ℂ × ℂ => tri t v s p.1 p.2)
  exact (show Continuous (fun p : ℂ × ℂ => shiftAmp p.2 s ^ 2 * shiftAmp p.2 p.1) by
    unfold shiftAmp; fun_prop).smul (dyn_cont t 0 (continuous_snd.add continuous_fst)
      ((bx_diff t v).continuous.comp (continuous_snd.add_const s)))

end FCI.Box
