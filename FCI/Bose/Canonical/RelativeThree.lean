module

public import FCI.Bose.Canonical.Center

/-!
# A single spectator and the charge-three center
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

theorem cx_cont {X : Type*} [TopologicalSpace X] (t : Twist) {f : X → ℂ} {w : X → Full L H K}
    (hf : Continuous f) (hw : Continuous w) :
    Continuous (fun x => cx L H K t (f x) (w x)) :=
  ((cx_diff L H K t).continuous.comp hf).clm_apply hw

variable (t : Twist) (v : Full L H K)

def tri (s a x : ℂ) := (shiftAmp x s ^ 2 * shiftAmp x a) •
  cx L H K t (x+a) (bx L H K t (x+s) v)
def triVec (s a : ℂ) := pack L H (tri t v s a)

theorem tri_cont (s a : ℂ) : Continuous (tri t v s a) := by
  have hs : Continuous (fun x => shiftAmp x s ^ 2 * shiftAmp x a) := by
    unfold shiftAmp
    fun_prop
  exact hs.smul (cx_cont t (continuous_id.add_const a)
    ((bx_diff t v).continuous.comp (continuous_id.add_const s)))

def relativeThree (u x : ℂ) :=
  cx L H K t (x+(-2*u/3)) (bx L H K t (x+u/3) v)

def fThree (u : ℂ) := cm L H 3 (relativeThree t v u) 0

theorem twist_add (L H : ℕ) (j : Site) (x u : ℂ) :
    mult t L H j (x+u) =
      mult t L H j x * Complex.exp (conj (wind L H j)*u) := by
  apply (starRingEnd ℂ).injective
  simpa only [map_mul,← Complex.exp_conj,starRingEnd_self_apply]
    using mult_inc L H t j x (conj u)

theorem relativeThree_charged (u : ℂ) : Charged L H t 3 (relativeThree t v u) := by
  constructor
  · exact cx_dyn t (differentiable_id.add_const _)
      ((bx_diff t v).comp (differentiable_id.add_const _))
  intro x j
  have he : mult t L H j (x+(-2*u/3)) * mult t L H j (x+u/3)^2 =
      mult t L H j x ^ 3 := by
    rw [twist_add,twist_add t L H j x (u/3),mul_pow,← Complex.exp_nat_mul]
    generalize mult t L H j x = c
    have hh : Complex.exp (conj (wind L H j)*(-2*u/3)) *
        Complex.exp ((2:ℕ)*(conj (wind L H j)*(u/3))) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    linear_combination c^3 * hh
  rw [relativeThree,relativeThree,add_right_comm x (wind L H j),
    add_right_comm x (wind L H j) (u/3),cx_turn,bx_turn,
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
      (cx_cont t (by fun_prop) ((bx_diff t v).continuous.comp (by fun_prop)))
  intro x
  simp only [viewed_origin,relativeThree]
  exact (cx_dyn t (f := fun u => x+(-2*u/3)) (by fun_prop)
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

end FCI.Bose.Canonical
