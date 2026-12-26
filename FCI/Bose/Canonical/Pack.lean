module

public import FCI.Bose.Canonical.Displacement
public import FCI.PackTaylor
public import FCI.CenterMass

/-!
# The normalized torus fiber and Taylor coefficients in the center variable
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

abbrev Cloud (L H K : ℕ) := IntegralSpace (2*L) H (Full L H K)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L H : ℕ)
def pack (f : ℂ → E) := Box.pack (2*L) H (fun x => f (small x))

theorem pack_norm {f : ℂ → E} (hf : Continuous f) :
    ‖pack L H f‖^2 = ∫ x in dom L H, ‖f (small x)‖^2 :=
  Box.pack_norm _ _ (hf.comp small_cont)

theorem pack_inner {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    ⟪pack L H f,pack L H g⟫_ℂ = ∫ x in dom L H, ⟪f (small x),g (small x)⟫_ℂ :=
  Box.pack_inner _ _ (hf.comp small_cont) (hg.comp small_cont)

theorem pack_smul {f : ℂ → E} (hf : Continuous f) (a : ℂ) :
    pack L H (fun x => a • f x) = a • pack L H f :=
  Box.pack_smul _ _ (hf.comp small_cont) a

theorem pack_add {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    pack L H (fun x => f x + g x) = pack L H f + pack L H g :=
  Box.pack_add _ _ (hf.comp small_cont) (hg.comp small_cont)

theorem pack_fin {ι : Type*} {f : ι → ℂ → E} {s : Finset ι}
    (hc : ∀ i ∈ s, Continuous (f i)) :
    pack L H (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pack L H (f i) :=
  Box.pack_fin _ _ (f := fun i x => f i (small x)) (fun i hi => (hc i hi).comp small_cont)

theorem pack_real {f : ℂ → E} (hc : Continuous f) (a : ℝ) :
    pack L H (fun x => a • f x) = a • pack L H f :=
  Box.pack_real _ _ (hc.comp small_cont) a

variable [CompleteSpace E] {f : ℂ → ℂ → E}
theorem pack_diff (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) :
    Differentiable ℂ (fun s => pack L H (f s)) :=
  Box.pack_diff _ _ (f := fun s x => f s (small x))
    (hc.comp (continuous_fst.prodMk (small_cont.comp continuous_snd))) (fun x => hd (small x))

theorem pack_tay (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) (n : ℕ) :
    tay (fun s => pack L H (f s)) n = pack L H (fun x => tay (fun s => f s x) n) :=
  Box.pack_tay _ _ (f := fun s x => f s (small x))
    (hc.comp (continuous_fst.prodMk (small_cont.comp continuous_snd))) (fun x => hd (small x)) n

end FCI.Bose.Canonical
