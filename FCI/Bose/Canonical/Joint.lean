module

public import FCI.Bose.Canonical.RelativeColumns
public import FCI.AnchorTerm

/-!
# Holomorphy of both independent relative coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

theorem pack_cont {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace X] (L H : ℕ) {f : X → ℂ → E} (hc : Continuous (Function.uncurry f)) :
    Continuous (fun s => pack L H (f s)) :=
  Box.pack_cont (2*L) H (f := fun s x => f s (small x))
    (hc.comp (continuous_fst.prodMk (small_cont.comp continuous_snd)))

def shape (a b : ℂ) := fFour t v a b 1

def form (a b : ℂ) := viewed 4 (relativeFour t v a b 1) 0

theorem shape_pack (a b : ℂ) : shape t v a b = pack L H (form t v a b) := fFour_eq ..

theorem shape_ray (a b z : ℂ) : shape t v (a*z) (b*z) = fFour t v a b z := by
  rw [shape,fFour_eq,fFour_eq]
  have h : relativeFour t v (a*z) (b*z) 1 = relativeFour t v a b z := by
    funext x
    simp only [relativeFour,mul_one]
    ring_nf
  rw [h]

theorem form_cont {X : Type*} [TopologicalSpace X] {a b f : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) :
    Continuous (fun x => form t v (a x) (b x) (f x)) := by
  simp only [form,viewed_origin,relativeFour]
  refine ((Complex.continuous_ofReal.comp (env_cont.comp hf)).pow 4).smul ?_
  exact cx_cont t (by fun_prop) (cx_cont t (by fun_prop)
    ((bx_diff t v).continuous.comp (by fun_prop)))

theorem form_diff {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (x : ℂ) :
    Differentiable ℂ (fun z => form t v (a z) (b z) x) := by
  simp only [form,viewed_origin,relativeFour]
  exact (cx_dyn t (by fun_prop) (cx_dyn t (by fun_prop)
    ((bx_diff t v).comp (by fun_prop)))).const_smul ((envelopeAt x:ℂ)^4)

theorem shape_cont : Continuous (Function.uncurry (shape t v)) := by
  change Continuous (fun p : ℂ × ℂ => shape t v p.1 p.2)
  simp only [shape_pack]
  exact pack_cont L H (f := fun p : ℂ × ℂ => form t v p.1 p.2)
    (form_cont t v (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd)

theorem shape_diff {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ (fun z => shape t v (a z) (b z)) := by
  simp only [shape_pack]
  exact pack_diff L H (f := fun z => form t v (a z) (b z))
    (form_cont t v (ha.continuous.comp continuous_fst)
      (hb.continuous.comp continuous_fst) continuous_snd) (form_diff t v ha hb)

theorem fFour_joint : Continuous (Function.uncurry (fFour t v 1)) := by
  change Continuous (fun p : ℂ × ℂ => fFour t v 1 p.1 p.2)
  simp_rw [← shape_ray]
  exact (shape_cont t v).comp (f := fun p : ℂ × ℂ => (1*p.2,p.1*p.2))
    ((continuous_const.mul continuous_snd).prodMk
    (continuous_fst.mul continuous_snd))

theorem fFour_b_diff (z : ℂ) : Differentiable ℂ (fun b => fFour t v 1 b z) := by
  simp_rw [← shape_ray]
  exact shape_diff t v (differentiable_const _) (differentiable_id.mul_const _)

end FCI.Bose.Canonical
