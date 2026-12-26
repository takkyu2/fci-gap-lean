module

public import FCI.Bose.Arc.Common
public import FCI.Bose.Net.Winding

/-!
# Relocating a normalized contact detector in either layer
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

def Plan.drift (p : Plan L H) (a : Site) (s : ℝ) (x : Cell L H) :=
  if p.mark x then s*pos a else 0

def Plan.anchor (p : Plan L H) (a : Site) (s : ℝ) (i : Index L H) :=
  pos (loc i.1) + p.drift a s i.1

theorem env_shift (z u : ℂ) :
    ‖envelope z‖ * ‖displacer u z‖ = ‖envelope (z+u)‖ := by
  simp only [envelope,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    abs_of_pos factor_pos]
  rw [mul_right_comm,Net.displacer_norm,envelopeAt,envelopeAt,norm_small,norm_small,← exp_add]
  congr 2; ring

theorem env_center (z : ℂ) (x : Site) :
    ‖envelope z‖ * ‖(Bose.multiplier 0 0 x z)⁻¹‖ = ‖envelope (z+pos x)‖ := by
  rw [norm_inv,norm_multiplier,← exp_neg,neg_sub,← Net.displacer_norm]
  exact env_shift _ _

omit [NeZero L] [NeZero H] in
theorem veil_row (t : Twist) (i : Index L H) (z : ℂ) :
    veil L H t z i = (Bose.multiplier 0 0 (loc i.1) z)⁻¹ • read L H t (z+pos (loc i.1)) := by
  funext j
  have hn : Bose.multiplier 0 0 (loc i.1) z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_multiplier]; exact (exp_pos _).ne')
  rw [veil,of_apply,Pi.smul_apply,smul_eq_mul,read,assay_centre,inv_mul_cancel_left₀ hn]
  rfl

theorem Safe.receive_row (h : Safe a p B) (s : ℝ) (z : ℂ) (i : Index L H) :
    ∃ c : ℂ, ‖envelope z‖ * ‖c‖ = ‖envelope (z+p.anchor a s i)‖ ∧
      p.receive a s z i = c • read L H p.t (z+p.anchor a s i) := by
  rw [show p.receive a s z i = (p.channel a s z (p.mark i.1) * p.basis a s (p.mark i.1)) i from rfl]
  cases e : p.mark i.1
  · refine ⟨(Bose.multiplier 0 0 (loc i.1) z)⁻¹,?_,?_⟩
    · simp only [Plan.anchor,Plan.drift,e,Bool.false_eq_true,↓reduceIte,add_zero]
      exact env_center z (loc i.1)
    change veil L H p.t z i ᵥ* Bose.plane L H p.t = _
    simp only [Plan.anchor,Plan.drift,e,Bool.false_eq_true,↓reduceIte,add_zero]
    rw [veil_row,smul_vecMul,read_lower]
  · let u := (s:ℂ) * pos a
    let w := z + pos (loc i.1)
    let M := (Bose.multiplier 0 0 (loc i.1) z)⁻¹
    have hx : z+p.anchor a s i = w+u := by simp only [Plan.anchor,Plan.drift,e,↓reduceIte,w,u,add_assoc]
    rw [hx]
    refine ⟨p.light a s i * (M * displacer u w),?_,?_⟩
    · rw [norm_mul,h.light,one_mul,norm_mul,← mul_assoc]
      unfold M w
      rw [env_center,env_shift]
    let t := p.twisted a s
    let G := phaseMat (p.light a s)
    change (G * veil L H t z * Gᴴ * (G * shift L H p.t u)) i = _
    have hg : Gᴴ * G = 1 := phase_left (h.light s)
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Gᴴ G,hg,Matrix.mul_one,Matrix.mul_assoc]
    funext j
    rw [show G = phaseMat (p.light a s) from rfl,phaseMat,diagonal_mul]
    change p.light a s i * (veil L H t z i ᵥ* shift L H p.t u) j = _
    have he : Sends L H p.t t u := torus_sends p.t a s
    rw [veil_row,smul_vecMul,read_shift he,smul_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    simp only [M,w,mul_assoc]

end FCI.Bose.Canonical.Arc
