module

public import FCI.Bose.Arc.Partition

/-!
# Stacking the stationary and the displaced physical spins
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
variable {p q : Mask L H} {A : Mono L H} {u : ℂ} {η : Twist}

abbrev Gauge (L H : ℕ) := Index L H → ℂ

def phaseMat (g : Gauge L H) : Mono L H := Matrix.diagonal g

def stack (A B : Mono L H) : Lift L H := Matrix.of fun i =>
  if i.1 then B i.2 else A i.2

def layers (t : Twist) (p q : Mask L H) (u : ℂ) (g : Gauge L H) :=
  stack (cut p * Bose.plane L H t) (phaseMat g * (cut q * shift L H t u))

variable {g : Gauge L H}

omit [NeZero L] [NeZero H] in
theorem stack_mul (A B T : Mono L H) : stack A B * T = stack (A*T) (B*T) := by
  apply Matrix.ext
  rintro ⟨_|_,i⟩ j <;> rfl

omit [NeZero L] [NeZero H] in
theorem sqv_stack (A B : Mono L H) (v : Index L H → ℂ) :
    sqv (stack A B *ᵥ v) = sqv (A *ᵥ v) + sqv (B *ᵥ v) := by
  rw [sqv_sum,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,sqv_sum,sqv_sum]
  rfl

omit [NeZero L] [NeZero H] in
theorem sqv_phase (hg : ∀ i, ‖g i‖ = 1) (v : Index L H → ℂ) :
    sqv (phaseMat g *ᵥ v) = sqv v := by
  simp only [sqv_sum,phaseMat,mulVec_diagonal,norm_mul,hg,one_mul]

theorem layers_samples (t : Twist) (p q : Mask L H) (u : ℂ) (g : Gauge L H) :
    Samples t (layers t p q u g) := by
  constructor
  · rw [layers,stack_mul,Matrix.mul_assoc,(plane_proj t).idem,Matrix.mul_assoc,
      Matrix.mul_assoc,shift_right]
  rintro ⟨_|_,i⟩
  · refine ⟨Bose.tile i,(p i.1:ℂ) * (scalar (loc i.1) i.2)⁻¹,?_⟩
    funext j
    change (cut p * Bose.plane L H t) i j = _
    rw [cut,diagonal_mul,Pi.smul_apply,smul_eq_mul,read,assay_sample,mul_assoc,
      inv_mul_cancel_left₀ (scalar_ne _ _)]
  · refine ⟨Bose.tile i+u,g i * (q i.1:ℂ) * ((scalar (loc i.1) i.2)⁻¹ *
      displacer u (Bose.tile i)),?_⟩
    funext j
    change (phaseMat g * (cut q * shift L H t u)) i j = _
    rw [phaseMat,cut,diagonal_mul,diagonal_mul,shift,Matrix.of_apply,Net.shifted,
      Pi.smul_apply,smul_eq_mul,read]
    ring

theorem Slack.cover (hs : Slack r C δ) (h : Fast r C (density L H t))
    (hf : Fast r C (shift L H t u * density L H t)) (ha : Bose.Sends L H t η u)
    (hp : Balanced δ p q) (hg : ∀ i, ‖g i‖ = 1) : Covered t (layers t p q u g) := by
  have hi (v : Index L H → ℂ) :
      reserve * quad (density L H t) v ≤ sqv ((layers t p q u g * density L H t) *ᵥ v) ∧
      sqv ((layers t p q u g * density L H t) *ᵥ v) ≤ ceiling * quad (density L H t) v := by
    have hm := hs.mix h hf (shift_law ha) hp (Bose.plane L H t *ᵥ v)
      (by rw [mulVec_mulVec,(plane_proj t).idem])
    dsimp only at hm
    rw [quad_mul,(plane_proj t).symm,lower_density,density_lower,
      mulVec_mulVec v (density L H t) (Bose.plane L H t),density_lower,
      mulVec_mulVec v (shift L H t u * density L H t) (Bose.plane L H t),
      Matrix.mul_assoc _ (density L H t),density_lower] at hm
    rw [layers,stack_mul,Matrix.mul_assoc,lower_density,Matrix.mul_assoc,
      Matrix.mul_assoc (cut q),sqv_stack,← mulVec_mulVec v (phaseMat g),sqv_phase hg,
      ← mulVec_mulVec,← mulVec_mulVec v (cut q)]
    exact hm
  exact ⟨fun v => (hi v).1,fun v => (hi v).2⟩

end FCI.Bose.Canonical.Arc
