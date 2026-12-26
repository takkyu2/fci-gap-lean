module

public import FCI.Bose.Canonical.Number
public import FCI.Bose.Interpolation

/-!
# Decoupling the upper band by physical interpolation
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
open Matrix
variable [NeZero L] [NeZero H] {w : Full L H K}

def upper (L H : ℕ) (t : Twist) := 1 - plane L H t

theorem upper_proj (t : Twist) : Fock.Projector (upper L H t) :=
  (plane_proj t).compl

theorem probe_upper (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (x : ℂ) :
    probe L H t x ᵥ* upper L H t = 0 := by
  funext i
  let b := fun j => upper L H t j i
  have hz : values L H (synth t b) = 0 := by
    rw [synth_samples]
    have hp : plane L H t * upper L H t = 0 := by
      rw [upper,mul_sub,mul_one,(plane_proj t).idem,sub_self]
    exact funext fun j => congrFun (congrFun hp j) i
  have he := (synth_section t b).interpolate.1
  rw [hz] at he
  have hu : synth t b x = 0 := by rw [← he]; simp [synth]
  simp only [vecMul,dotProduct,probe,mul_assoc,← mul_sum]
  change _ * (_ * synth t b x) = 0
  rw [hu,mul_zero,mul_zero]

theorem row_number (t : Twist) (x : ℂ) (hv : Below n v) (hk : n < K) :
    row L H K t x (number K (upper L H t) v) =
      number K (upper L H t) (row L H K t x v) := by
  rw [row,mode_number (upper_proj t) _ hv hk,probe_upper]
  simp [mode_apply]

theorem remove_number (t : Twist) (x : ℂ) (hv : Below n v) (hk : n < K) :
    removed t (number K (upper L H t) v) x = number K (upper L H t) (removed t v x) := by
  simp only [removed,hitAt,pair_apply,map_smul]
  rw [show mode K (probe L H t x) = row L H K t x from rfl,row_number t x hv hk,
    row_number t x (v:=row L H K t x v) (hv.mode _) hk]

end FCI.Bose.Canonical
