module

public import FCI.OneBody

/-!
# Decomposable two- and three-fermion detectors

On the range of an ordered product of annihilators, the product
times its adjoint is a scalar. No linear independence is needed.
-/

@[expose] public section
noncomputable section
open Module Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def word : List (ι → ℂ) → Op ι
  | [] => LinearMap.id
  | v :: vs => (mode v).comp (word vs)

theorem word_killed {v : ι → ℂ} {vs : List (ι → ℂ)} (h : v ∈ vs) (x : State ι) :
    mode v (word vs x) = 0 := by
  induction vs with
  | nil => simp at h
  | cons w ws ih =>
    rw [word,LinearMap.comp_apply]
    rcases List.mem_cons.mp h with e | e
    · subst w
      exact mode_self _ _
    · rw [mode_mode,ih e,map_zero,neg_zero]

omit [DecidableEq ι] in
def overlap (v w : ι → ℂ) := ∑ i, v i * conj (w i)

theorem cross (v w : ι → ℂ) (x : State ι) :
    mode v (LinearMap.adjoint (mode w) x) =
      overlap v w • x - LinearMap.adjoint (mode w) (mode v x) := by
  rw [eq_sub_iff_add_eq]
  exact car _ _ _

theorem cross_empty (v w : ι → ℂ) {x : State ι} (h : mode v x = 0) :
    mode v (LinearMap.adjoint (mode w) x) = overlap v w • x := by
  rw [cross,h,map_zero,sub_zero]

omit [DecidableEq ι] in
def minor (u v p q : ι → ℂ) :=
  overlap v q * overlap u p - overlap v p * overlap u q

theorem two_empty (u v p q : ι → ℂ) {x : State ι} (hu : mode u x = 0) (hv : mode v x = 0) :
    word [u,v] (LinearMap.adjoint (word [p,q]) x) = minor u v p q • x := by
  simp only [word,LinearMap.adjoint_comp,LinearMap.adjoint_id,LinearMap.comp_apply,LinearMap.id_apply]
  rw [cross v q,cross_empty _ _ hv,map_sub,map_smul,map_smul,map_smul,cross_empty _ _ hu,
    cross_empty _ _ hu,minor,sub_smul,mul_smul,mul_smul]

theorem three_empty (u v w p q r : ι → ℂ) {x : State ι}
    (hu : mode u x = 0) (hv : mode v x = 0) (hw : mode w x = 0) :
    word [u,v,w] (LinearMap.adjoint (word [p,q,r]) x) =
      (overlap w r * minor u v p q - overlap w q * minor u v p r +
        overlap w p * minor u v q r) • x := by
  let a := fun z : ι → ℂ => LinearMap.adjoint (mode z)
  have e (y : State ι) : word [u,v,w] y = word [u,v] (mode w y) := rfl
  have f (s t : ι → ℂ) : LinearMap.adjoint (word [s,t]) x = a t (a s x) := by
    simp [word,LinearMap.adjoint_comp,a]
  have g : LinearMap.adjoint (word [p,q,r]) x = a r (a q (a p x)) := by
    simp [word,LinearMap.adjoint_comp,a]
  have h (s t : ι → ℂ) := two_empty u v s t hu hv
  simp only [f] at h
  rw [e,g]
  have hc (s : ι → ℂ) (y : State ι) : mode w (a s y) =
      overlap w s • y - a s (mode w y) := cross _ _ _
  rw [hc,hc q,cross_empty _ _ hw]
  simp only [map_sub,map_smul,h,add_smul,sub_smul,mul_smul]
  abel

def Scaled (L : Op ι) := ∃ z : ℂ, ∀ x, L (LinearMap.adjoint L (L x)) = z • L x

theorem scaled_two (u v : ι → ℂ) : Scaled (word [u,v]) :=
  ⟨minor u v u v,fun _ => two_empty u v u v (word_killed (by simp) _) (word_killed (by simp) _)⟩

theorem scaled_three (u v w : ι → ℂ) : Scaled (word [u,v,w]) :=
  ⟨_,fun _ => three_empty u v w u v w (word_killed (by simp) _)
    (word_killed (by simp) _) (word_killed (by simp) _)⟩

end FCI.Fock
