module

public import FCI.ThreeLeg

/-!
# Exact separation of the charge-three center
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def relativeThree (u x : ℂ) :=
  mModes L H t (x+(-2*u/3)) 0 (bx L H t (x+u/3) v)

def fThree (u : ℂ) := cm L H 3 (relativeThree t v u) 0

theorem twist_add (L H : ℕ) (j : Site) (x u : ℂ) :
    twistFactor t L H j (x+u) =
      twistFactor t L H j x * Complex.exp (conj (periods L H j)*u) := by
  rw [twistFactor,twistFactor,mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    periods_pos]
  congr 2
  ring

theorem shift_zero' (L H : ℕ) (j : Site) (x : ℂ) :
    mModes L H t (x+periods L H j) 0 = twistFactor t L H j x • mModes L H t x 0 :=
  m_zero ..

theorem relativeThree_charged (u : ℂ) : Charged L H t 3 (relativeThree t v u) := by
  constructor
  · exact dyn_diff t 0 (differentiable_id.add_const _)
      ((bx_diff t v).comp (differentiable_id.add_const _))
  intro x j
  have he : twistFactor t L H j (x+(-2*u/3)) * twistFactor t L H j (x+u/3)^2 =
      twistFactor t L H j x ^ 3 := by
    rw [twist_add,twist_add t L H j x (u/3),mul_pow,← Complex.exp_nat_mul]
    generalize twistFactor t L H j x = c
    have hh : Complex.exp (conj (periods L H j)*(-2*u/3)) *
        Complex.exp ((2:ℕ)*(conj (periods L H j)*(u/3))) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    linear_combination c^3 * hh
  rw [relativeThree,relativeThree,add_right_comm x (periods L H j),
    add_right_comm x (periods L H j) (u/3),shift_zero',bx_shift,
    LinearMap.smul_apply,map_smul,← mul_smul,he]

theorem relativeThree_center (s a : ℂ) :
    triVec t v s a = cm L H 3 (relativeThree t v (s-a)) ((2*s+a)/3) := by
  have he (x : ℂ) : shiftAmp x s ^ 2 * shiftAmp x a = shiftAmp x ((2*s+a)/3) ^ 3 := by
    simp only [shiftAmp,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold triVec cm
  congr 1
  funext x
  rw [tri,viewed,relativeThree,he,show x+(2*s+a)/3+(-2*(s-a)/3) = x+a by ring,
    show x+(2*s+a)/3+(s-a)/3 = x+s by ring]

theorem fThree_eq (u : ℂ) : fThree t v u = triVec t v (u/3) (-2*u/3) := by
  rw [relativeThree_center,show u/3- -2*u/3 = u by ring,
    show (2*(u/3)+ -2*u/3)/3 = 0 by ring,fThree]

theorem fThree_diff : Differentiable ℂ (fThree t v) := by
  apply pack_diff L H (f := fun u => viewed 3 (relativeThree t v u) 0)
  · change Continuous (fun p : ℂ × ℂ => viewed 3 (relativeThree t v p.1) 0 p.2)
    simp only [viewed_origin,relativeThree]
    exact ((Complex.continuous_ofReal.comp (env_cont.comp continuous_snd)).pow 3).smul
      (dyn_cont t 0 (by fun_prop) ((bx_diff t v).continuous.comp (by fun_prop)))
  intro x
  simp only [viewed_origin,relativeThree]
  exact (dyn_diff t 0 (f := fun u => x+(-2*u/3)) (by fun_prop)
    ((bx_diff t v).comp (f := fun u => x+u/3) (by fun_prop))).const_smul ((envelopeAt x:ℂ)^3)

theorem triVec_inner [NeZero L] [NeZero H] (s a r b : ℂ) :
    ⟪triVec t v s a,triVec t v r b⟫_ℂ =
      Complex.exp ((2*conj s+conj a)*(2*r+b)/3) * ⟪fThree t v (s-a),fThree t v (r-b)⟫_ℂ := by
  rw [relativeThree_center,relativeThree_center,
    (relativeThree_charged t v (s-a)).polarized (relativeThree_charged t v (r-b))]
  unfold fThree
  congr 2
  simp only [map_div₀,map_add,map_mul,map_ofNat]
  push_cast
  ring

end FCI.Box
