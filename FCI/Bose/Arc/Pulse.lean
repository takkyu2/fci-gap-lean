module

public import FCI.Bose.Arc.Anchor
public import FCI.Bose.Canonical.OrbitTiles

/-!
# Norm and periodicity of the cell detector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}
variable {X : Lift L H} {D : Drop L H} {b' : Bool}
open JetSeries Radial
variable {ψ φ : Double L H}

def Plan.signal (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) (z : ℂ) :=
  envelope z • p.probes a s z i

def Plan.pulse (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) (z : ℂ) :
    Module.End ℂ (Double L H) :=
  let r := Bose.row (p.signal a s i z)
  (coeff:ℂ) • (r.comp r)

omit [NeZero L] [NeZero H] in
theorem pair_global (f : SiteId L H → ℂ) (c : ℂ) (ψ : Double L H) :
    ‖(coeff:ℂ) • Bose.row (c • f) (Bose.row (c • f) ψ)‖ =
      ‖(coeff:ℂ)‖ * (‖c‖ * (‖c‖ * ‖Bose.row f (Bose.row f ψ)‖)) := by
  have e : Bose.row (c • f) = c • Bose.row f := by
    simp only [Bose.row,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]
  rw [e,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  simp only [norm_smul]

theorem Safe.pulse_norm (h : Safe a p B) (s : ℝ) (i : Index L H) (z : ℂ) (ψ : Double L H) :
    ‖p.pulse a s i z ψ‖ =
    ‖takePair p.t (p.dual a s) (z+p.anchor a s i) ψ‖ := by
  obtain ⟨c,hc,he⟩ := h.receive_row s z i
  have hh : p.signal a s i z = (envelope z*c) • dualRow p.t (p.dual a s) (z+p.anchor a s i) := by
    change envelope z • (p.receive a s z i ᵥ* p.dual a s) = _
    rw [he,smul_vecMul,smul_smul]; rfl
  simp only [Plan.pulse,takePair,LinearMap.smul_apply,LinearMap.comp_apply,beam,hh,
    pair_global,norm_mul,hc]

theorem Assured.mosaic {X : Lift L H} (h : Assured t X) (ψ : Double L H) :
    let F := fun z => ‖takePair t (inverse t X) z ψ‖^2
    Continuous F ∧ (∫ z in dom L H, F z) =
      ∑ i : Index L H, ∫ u in patch, F (Bose.tile i + u) := by
  obtain ⟨T,_,he⟩ := (h.recover.dual h.samples (h.cover.band h.recover)).realize
  let F := fun z => ‖takePair t (inverse t X) z ψ‖^2
  have hx : F = mass T (includeSpin 2 ψ) := by
    funext z
    rw [mass,spinHit_eq,spin_norm]
    simp only [F,spinHit,takePair,he,beam]
  have hc : Continuous F := by rw [hx]; exact mass_cont _ _
  have hp (z : ℂ) (j : Site) : F (z+periods (2*L) H j) = F z := by
    rw [hx]; exact mass_move _ _ _ _
  exact ⟨hc,by simpa only [add_zero] using mosaic_shift (L:=L) (H:=H) F hc hp 0⟩

theorem Safe.pulse_zero (h : Safe a p B)
    (hψ : Grounded p.t (p.frame a s) (p.dual a s) ψ) (i : Index L H) (z : ℂ) :
    p.pulse a s i z ψ = 0 := by
  apply norm_eq_zero.mp
  rw [h.pulse_norm,hψ.2,norm_zero]

end FCI.Bose.Canonical.Arc
