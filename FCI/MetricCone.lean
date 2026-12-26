module

public import FCI.MetricSkew

/-!
# A two-sided locality bound for arbitrary input radii
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Filtering Radius Screen
variable [NeZero L] [NeZero H] {r M C R l : ℝ} {x : Cell L H} {A : EndC L H}

def confined (x : Cell L H) (R e : ℝ) (A : EndC L H) :=
  ∃ B, Supported (sites (inside x (R^2))) 0 B ∧ ‖A-B‖ ≤ e

def reach (r M : ℝ) := rootVolume (r/2) 0 * exp (Radius.speed (rootVolume (r/2) 0) M+1)

theorem confine (hr : 0 < r)
    (he : Radius.error (Supported.space (sites ((Scale.rooted L H hr).region x R)) 0) A ≤
      C*exp (4*r*l)*rootVolume (r/2) 0*exp ((Radius.speed (rootVolume (r/2) 0) M+1)*1-(r/2)*R))
    (hR : 0 ≤ R) :
    confined x R (C*reach r M*attenuation (r/2) (R-8*l)) A := by
  rw [root_region _ hR] at he
  obtain ⟨B,hb,hi⟩ := nearest (Supported.space (sites (inside x (R^2))) 0) A
  refine ⟨B,hb,hi.symm.le.trans (he.trans_eq ?_)⟩
  rw [reach,attenuation,mul_one,show Radius.speed (rootVolume (r/2) 0) M+1-r/2*R =
    Radius.speed (rootVolume (r/2) 0) M+1 + (-(r/2)*(R-8*l)) + -(4*r*l) by ring,
    exp_add,exp_add,exp_neg]
  field_simp

theorem both {G : ℝ → EndC L H} (hr : 0 < r) (h : Driven G C) (hm : 0 ≤ M)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, Distributed (Scale.rooted L H hr) M (G s))
    (hl : 0 ≤ l) (ha : Supported (sites (inside x (l^2))) 0 A) (hR : 0 ≤ R) :
    let ε := ‖A‖*reach r M*attenuation (r/2) (R-8*l)
    confined x R ε (Flow.pull (ordered G 1) A) ∧
      confined x R ε (Flow.pull (star (ordered G 1)) A) := by
  have hh : DrivenOn (Scale.rooted L H hr) M 1 G (Radius.push G A) :=
    ⟨zero_le_one,hm,push_deriv h A,fun s _ => h.skew s,hg⟩
  have hi : Series (Scale.rooted L H hr) x (‖A‖*exp (4*r*l)) A :=
    Series.atom hl (by rw [root_region _ hl]; exact ha)
  refine ⟨confine hr (pull_error h hm zero_le_one hg hi R) hR,?_⟩
  rw [Flow.pull_apply,star_star]
  exact confine hr (hh.region (c := x) (N := ‖A‖*exp (4*r*l)) (by
    rw [Radius.push,h.init,star_one,one_mul,mul_one]; exact hi) R) hR

end MetricPath
end FCI.Box
