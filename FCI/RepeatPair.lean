module

public import FCI.AnchorTerm

/-!
# A pair displaced from another pair, with the first center integrated
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol _root_.FCI.Frame

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def repeatField (s x : ℂ) := shiftAmp x s ^ 2 • bx L H t (x+s) (bn t v x)
def repeatVec (s : ℂ) := pack L H (repeatField t v s)

theorem repeat_joint : Continuous (Function.uncurry (repeatField t v)) :=
  ((amp_joint.comp continuous_swap).pow 2).smul
    (bx_dyn t (continuous_snd.add continuous_fst) ((bn_cont t v).comp continuous_snd))

theorem repeatVec_diff : Differentiable ℂ (repeatVec t v) :=
  pack_diff L H (repeat_joint t v) (fun x => viewed_diff 2 (bx_diff t (bn t v x)) x)

theorem repeat_center (s : ℂ) :
    repeatVec t v s = cm L H 4 (twin t v (-2*s)) (s/2) := by
  unfold repeatVec cm
  congr 1
  funext x
  have he : shiftAmp x s ^ 2 * (envelopeAt x:ℂ)^2 = shiftAmp x (s/2)^4 := by
    rw [shiftAmp_eq,shiftAmp_eq,mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    push_cast
    rw [show (4:ℂ)*(-conj x*(s/2)) = 2*(-conj x*s) by ring]
    ring
  rw [repeatField,bn,map_smul,← mul_smul,he,viewed,twin,
    show x+s/2 + -(-2*s)/4=x+s by ring,show x+s/2+ -2*s/4=x by ring]

theorem repeat_point (s x : ℂ) :
    exp (-2*‖s‖^2) * ‖repeatField t v s x‖^2 = mDensity t (bn t v x) (x+s) := by
  rw [repeatField,norm_smul,norm_pow,mul_pow,amplitude_sq,mul_pow,← exp_nat_mul,← mul_assoc,
    ← mul_assoc,← exp_add,← pow_mul,show 2*2=4 by decide,env_four]
  push_cast
  rw [show -2*‖s‖^2+2*‖s‖^2=0 by ring,exp_zero,one_mul]
  rfl

theorem right_slice {E : Type*} [TopologicalSpace E] {f : ℂ → ℂ → E}
    (hf : Continuous (Function.uncurry f)) (s : ℂ) : Continuous (f s) :=
  hf.comp ((continuous_const (y := s)).prodMk continuous_id)

theorem repeat_norm (s : ℂ) :
    exp (-2*‖s‖^2) * ‖repeatVec t v s‖^2 =
      ∫ x in tile L H 0, mDensity t (bn t v x) (x+s) := by
  have hc : Continuous (repeatField t v s) :=
    right_slice (repeat_joint t v) s
  have he := pack_norm L H (f := repeatField t v s) hc
  change ‖repeatVec t v s‖^2 = _ at he
  rw [he,← integral_const_mul]
  apply setIntegral_congr_fun (compact_tile ..).measurableSet
  intro x _
  exact repeat_point t v s x

variable [NeZero L] [NeZero H]

theorem repeat_inner (s r : ℂ) :
    ⟪repeatVec t v s,repeatVec t v r⟫_ℂ =
      Complex.exp (1*conj s*r) * ⟪twinVec t v (-2*s),twinVec t v (-2*r)⟫_ℂ := by
  rw [repeat_center,repeat_center,(twin_charged t v _).polarized (twin_charged t v _)]
  simp only [twinVec,map_div₀,map_ofNat]
  push_cast
  ring_nf

theorem repeat_split (p : ℕ) :
    ‖tay (repeatVec t v) p‖^2 =
      ∑ d ∈ range (p+1), 4^d / (p-d).factorial * ‖tay (twinVec t v) d‖^2 := by
  have h := ip_factor (repeatVec_diff t v) (repeatVec_diff t v)
    (twinVec_diff t v) (-2) (-2) 1
      (by push_cast; exact repeat_inner t v) p
  rw [← ip_self,h]
  exact sum_congr rfl fun d _ => by
    rw [one_pow,← mul_assoc ((-2:ℝ)^d),← mul_pow,show (-2:ℝ) * -2=4 by ring]
    ring

end FCI.Box
