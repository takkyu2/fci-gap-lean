module

public import FCI.Bose.Arc.Density

/-!
# From a moving analysis matrix and its left inverse to a spin gap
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
variable {X : Lift L H} {D : Drop L H}

def dualRow (t : Twist) (D : Drop L H) (z : ℂ) := read L H t z ᵥ* D
def formMat (t : Twist) (X : Lift L H) :=
  X * density L H t * Xᴴ

structure Inverts (t : Twist) (X : Lift L H) (D : Drop L H) : Prop where
  lo : X * Bose.plane L H t = X
  range_eq : Bose.plane L H t * D = D
  retract : D * X = Bose.plane L H t
  herm : (X * D)ᴴ = X * D

structure Samples (t : Twist) (X : Lift L H) : Prop where
  lo : X * Bose.plane L H t = X
  sample : ∀ i, ∃ z u, X i = (u:ℂ) • read L H t z

theorem Inverts.proj (h : Inverts t X D) : Fock.Projector (X*D) :=
  ⟨h.herm,by rw [Matrix.mul_assoc,← Matrix.mul_assoc D,h.retract,h.range_eq]⟩

theorem Inverts.drop (h : Inverts t X D) : D * (X*D) = D := by
  rw [← Matrix.mul_assoc,h.retract,h.range_eq]

variable [NeZero L] [NeZero H]

theorem Inverts.covariance (h : Inverts t X D) :
    D * (formMat t X + (1-X*D)) * Dᴴ = density L H t := by
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,h.drop,sub_self,add_zero,formMat,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h.retract,lower_density,Matrix.mul_assoc,
    ← conjTranspose_mul,h.retract,(plane_proj t).symm,density_lower]

theorem Inverts.dual (h : Inverts t X D) (hs : Samples t X)
    (hb : Band (formMat t X + (1-X*D))) :
    Dual t (X*D) (formMat t X + (1-X*D)) (dualRow t D) := by
  refine ⟨hb,fun i => sheet_dot (f:=read L H t) (assay_sheet t) (fun j => D j i),
    fun z w => ?_,h.proj,fun z => ?_,fun i => ?_⟩
  · rw [dualRow,dualRow,star_vecMul,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,
      ← Matrix.mul_assoc D,h.covariance,read_density]
  · rw [dualRow,vecMul_vecMul,h.drop]
  · obtain ⟨z,u,hs⟩ := hs.sample i
    refine ⟨z,u,?_⟩
    change X i ᵥ* D = _
    rw [hs,smul_vecMul,dualRow]

def beam (t : Twist) (D : Drop L H) (z : ℂ) := envelope z • dualRow t D z

def takePair (t : Twist) (D : Drop L H) (z : ℂ) : Module.End ℂ (Double L H) :=
  let a := Bose.row (beam t D z)
  (coeff:ℂ) • (a.comp a)

def chargeCost (t : Twist) (X : Lift L H) (D : Drop L H) (ψ : Double L H) :=
  weight * (∫ z in dom L H, ‖takePair t D z ψ‖^2) +
    Fock.energy (hop (1-X*D)) ψ

def Grounded (t : Twist) (X : Lift L H) (D : Drop L H) (ψ : Double L H) : Prop :=
  Low (X*D) ψ ∧ ∀ z, takePair t D z ψ = 0

theorem measured_gap :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ (t : Twist) (X : Lift L H) (D : Drop L H), Samples t X → Inverts t X D →
      Band (formMat t X + (1-X*D)) → ∀ ψ : Double L H, ∃ φ : Double L H,
        Grounded t X D φ ∧ 1/25 * ‖ψ-φ‖^2 ≤ chargeCost t X D ψ := by
  obtain ⟨m,hm⟩ := uniform_compression
  refine ⟨m,fun L H _ _ hl hh t X D hs hd hb ψ => ?_⟩
  obtain ⟨T,hp,he⟩ := (hd.dual hs hb).realize
  obtain ⟨φ,hφ,hu⟩ := hm L H hl hh T ψ
  have hx (z : ℂ) : spinHit L H T z = takePair t D z := by
    simp only [spinHit,takePair,he,beam]
  rw [spinCost_zero] at hφ
  refine ⟨φ,?_,?_⟩
  · simpa only [Grounded,hx,plane,hp] using hφ
  · simpa only [spinCost,spinContact,spinHigh,hx,upper,plane,hp,chargeCost] using hu

end FCI.Bose.Canonical.Arc
