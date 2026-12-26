module

public import FCI.TaylorSwap

/-!
# Two moving pairs in the degree-four bundle
-/

@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol _root_.FCI.Frame Fock

theorem pack_cont {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace X] (L H : ℕ) {f : X → ℂ → E}
    (hc : Continuous (Function.uncurry f)) :
    Continuous (fun s => pack L H (f s)) := by
  let F : C(X × tileSet L H,E) := ⟨fun p => f p.1 p.2.val,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have he (s : X) : pack L H (f s) = ContinuousMap.toLp 2 (onPatch L H) ℂ (F.curry s) := by
    have h : Continuous (f s) := hc.comp (continuous_const.prodMk continuous_id)
    rw [pack,dite_eq_left h]; rfl
  simp_rw [he]
  exact (ContinuousMap.toLp 2 (onPatch L H) ℂ).continuous.comp F.curry.continuous

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem bx_dyn {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {g : X → Space L H} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => bx L H t (f x) (g x)) :=
  dyn_cont t 0 hf (dyn_cont t 1 hf hg)

theorem bx_hol {f : ℂ → ℂ} {g : ℂ → Space L H} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => bx L H t (f x) (g x)) :=
  dyn_diff t 0 hf (dyn_diff t 1 hf hg)

def twin (z x : ℂ) := bx L H t (x+(-z/4)) (bx L H t (x+z/4) v)
def twinVec (z : ℂ) := cm L H 4 (twin t v z) 0

theorem twin_charged (z : ℂ) : Charged L H t 4 (twin t v z) := by
  constructor
  · exact bx_hol t (differentiable_id.add_const _) ((bx_diff t v).comp (differentiable_id.add_const _))
  intro x j
  have he : twistFactor t L H j (x+ -z/4)^2 * twistFactor t L H j (x+z/4)^2 =
      twistFactor t L H j x ^ 4 := by
    rw [← mul_pow,twist_add,twist_add t L H j x (z/4),mul_mul_mul_comm,← Complex.exp_add,
      show conj (periods L H j)*(-z/4)+conj (periods L H j)*(z/4) = 0 by ring,Complex.exp_zero]
    ring
  rw [twin,twin,add_right_comm x (periods L H j),
    add_right_comm x (periods L H j) (z/4),bx_shift,bx_shift,map_smul,← mul_smul,he]

theorem twin_host : Continuous (Function.uncurry (fun z => viewed 4 (twin t v z) 0)) := by
  change Continuous (fun p : ℂ × ℂ => viewed 4 (twin t v p.1) 0 p.2)
  simp only [viewed_origin,twin]
  exact ((Complex.continuous_ofReal.comp (env_cont.comp continuous_snd)).pow 4).smul
    (bx_dyn t (by fun_prop) ((bx_diff t v).continuous.comp (by fun_prop)))

theorem twinVec_diff : Differentiable ℂ (twinVec t v) := by
  apply pack_diff L H (twin_host t v)
  intro x
  simp only [viewed_origin,twin]
  exact (bx_hol t (by fun_prop) ((bx_diff t v).comp (by fun_prop))).const_smul
    ((envelopeAt x:ℂ)^4)

end FCI.Box
