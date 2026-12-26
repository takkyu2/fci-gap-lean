module

public import FCI.ThreeLeg

/-!
# Writing the physical exchange kernel as a product of translated sections
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Radial

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def bareTri (x y : ℂ) := mModes L H t y 0 (bx L H t x v)
def bareVelocity (x y : ℂ) := mModes L H t y 1 (bx L H t x v) - conj x • bareTri t v x y
def pairFactor (x y : ℂ) := (envelopeAt y:ℂ) * (envelopeAt x:ℂ)^2
def triFactor (x s a : ℂ) := shiftAmp x s ^ 2 * shiftAmp x a

theorem bareTri_eq (x y : ℂ) :
    dressed L H t y 0 (bn t v x) = pairFactor x y • bareTri t v x y := by
  rw [dressed_zero,bn,map_smul,pairFactor,mul_smul,bareTri]

theorem bareVelocity_eq (x y : ℂ) :
    dressed L H t y 1 (bn t v x) + conj (y-x) • dressed L H t y 0 (bn t v x) =
      pairFactor x y • bareVelocity t v x y := by
  rw [dressed_one,bareTri_eq,bn,map_smul,map_smul,map_sub,bareVelocity,pairFactor,bareTri]
  module

theorem bareVelocity_rev (x y : ℂ) :
    dressed L H t x 1 (bn t v y) - conj (y-x) • dressed L H t x 0 (bn t v y) =
      pairFactor y x • bareVelocity t v y x := by
  rw [← bareVelocity_eq,← neg_sub y x,map_neg,neg_smul,sub_eq_add_neg]

theorem triVelocity_rev (x u : ℂ) :
    triD t v u 0 x - conj u • tri t v u 0 x =
      triFactor x u 0 • bareVelocity t v (x+u) x := by
  rw [triD,tri,triFactor,bareVelocity,bareTri,add_zero,map_add]
  module

theorem triScalar (x u : ℂ) :
    carrier x (x+u) * (conj (pairFactor x (x+u)) * pairFactor (x+u) x) =
      (bell 2 u:ℂ) * (conj (triFactor x 0 u) * triFactor x u 0) := by
  simp only [carrier,pairFactor,triFactor,map_mul,map_pow,Complex.conj_ofReal,shiftAmp,
    ← Complex.exp_conj,map_sub,map_neg,map_div₀,map_ofNat,starRingEnd_self_apply]
  simp only [env_complex,bell,Complex.ofReal_exp,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,← Complex.mul_conj,map_add,map_zero]
  push_cast
  ring

theorem singlePlane_translated (x u : ℂ) :
    singlePlane t v x (x+u) = (bell 2 u:ℂ) *
      (⟪triD t v 0 u x,triD t v u 0 x - conj u • tri t v u 0 x⟫_ℂ +
       ⟪tri t v 0 u x,tri t v u 0 x⟫_ℂ) := by
  have hs : triD t v 0 u x = triFactor x 0 u • bareVelocity t v x (x+u) := by
    rw [triD,add_zero]; rfl
  have ha : tri t v 0 u x = triFactor x 0 u • bareTri t v x (x+u) := by
    rw [tri,add_zero]; rfl
  have hb : tri t v u 0 x = triFactor x u 0 • bareTri t v (x+u) x := by
    rw [tri,add_zero]; rfl
  rw [singlePlane_factor,bareVelocity_eq,bareVelocity_rev,bareTri_eq,bareTri_eq,
    triVelocity_rev,hs,ha,hb]
  simp only [inner_smul_left,inner_smul_right]
  linear_combination (⟪bareVelocity t v x (x+u),bareVelocity t v (x+u) x⟫_ℂ +
    ⟪bareTri t v x (x+u),bareTri t v (x+u) x⟫_ℂ) * triScalar x u

theorem averaged_translated (u : ℂ) :
    averagedSingle t v u = (bell 2 u:ℂ) *
      (⟪triVel t v 0 u,triVel t v u 0 - conj u • triVec t v u 0⟫_ℂ +
       ⟪triVec t v 0 u,triVec t v u 0⟫_ℂ) := by
  have hi {f g : ℂ → Space L H} (hf : Continuous f) (hg : Continuous g) :
      IntegrableOn (fun x => ⟪f x,g x⟫_ℂ) (tile L H 0) :=
    (hf.inner hg).continuousOn.integrableOn_compact (compact_tile ..)
  simp only [averagedSingle,singlePlane_translated,integral_const_mul,inner_sub_right,
    inner_smul_right,triVel,triVec,pack_inner L H (triD_cont ..) (triD_cont ..),
    pack_inner L H (triD_cont ..) (tri_cont ..),pack_inner L H (tri_cont ..) (tri_cont ..)]
  have h₁ := hi (triD_cont t v 0 u) (triD_cont t v u 0)
  have h₂ := (hi (triD_cont t v 0 u) (tri_cont t v u 0)).const_mul (conj u)
  have h₃ := hi (tri_cont t v 0 u) (tri_cont t v u 0)
  rw [integral_add (f := fun x => ⟪triD t v 0 u x,triD t v u 0 x⟫_ℂ -
    conj u * ⟪triD t v 0 u x,tri t v u 0 x⟫_ℂ) (h₁.sub h₂) h₃,integral_sub h₁ h₂,
    integral_const_mul]

end FCI.Box
