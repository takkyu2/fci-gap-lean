module

public import FCI.CellLegs

/-!
# Quartic expansion of the contact with real control parameter
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

abbrev TwoLeg := Bool × Bool
abbrev FourLeg := TwoLeg × TwoLeg

def b₂ (s : ℝ) (i : TwoLeg) := basis s i.1 * basis s i.2
def b₄ (s : ℝ) (i : FourLeg) := conj (b₂ s i.1) * b₂ s i.2
def d₂ (s : ℝ) (i : TwoLeg) := slope i.1 * basis s i.2 + basis s i.1 * slope i.2
def d₄ (s : ℝ) (i : FourLeg) := conj (d₂ s i.1) * b₂ s i.2 + conj (b₂ s i.1) * d₂ s i.2

theorem b₂_deriv (s : ℝ) (i : TwoLeg) :
    HasDerivAt (fun u : ℝ => b₂ u i) (d₂ s i) s :=
  (basis_deriv s i.1).mul (basis_deriv s i.2)

theorem b₂_bar (s : ℝ) (i : TwoLeg) : conj (b₂ s i) = b₂ s i := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [b₂,basis]

theorem d₂_bar (s : ℝ) (i : TwoLeg) : conj (d₂ s i) = d₂ s i := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [d₂,basis,slope]

theorem b₄_deriv (s : ℝ) (i : FourLeg) :
    HasDerivAt (fun u : ℝ => b₄ u i) (d₄ s i) s := by
  simp only [b₄,d₄,b₂_bar,d₂_bar]
  exact (b₂_deriv s i.1).mul (b₂_deriv s i.2)

theorem d₄_cont (i : FourLeg) : Continuous (fun u : ℝ => d₄ u i) := by
  have hc (j : Bool) : Continuous (fun u => basis u j) :=
    continuous_iff_continuousAt.mpr fun s => (basis_deriv s j).continuousAt
  simp only [d₄,d₂,b₂]
  fun_prop

variable (θ : Twist) (x : Cell L H) (z : ℂ) {s : ℝ}

def twoLeg (i : TwoLeg) :=
  atCell (edge θ i.1) x z 0 * atCell (edge θ i.2) x z 1

def fourLeg (i : FourLeg) := (intensity none z:ℂ) • (star (twoLeg θ x z i.1) * twoLeg θ x z i.2)

def square (t : Deformation) (x : Cell L H) (z : ℂ) :=
  (intensity none z:ℂ) • (star (localPairOp t x z) * localPairOp t x z)

theorem twoLeg_cont (i : TwoLeg) : Continuous (fun y => twoLeg θ x y i) :=
  (cell_cont _ x 0).mul (cell_cont _ x 1)

theorem fourLeg_cont (i : FourLeg) : Continuous (fun y => fourLeg θ x y i) :=
  (Complex.continuous_ofReal.comp (intensity_cont none)).smul
    ((twoLeg_cont θ x i.1).star.mul (twoLeg_cont θ x i.2))

theorem pair_sum (hs : s ∈ Set.Icc (0:ℝ) 1) :
    localPairOp (path θ hs) x z = ∑ i : TwoLeg, b₂ s i • twoLeg θ x z i := by
  rw [localPairOp,atCell_eq θ x z hs 0 (by decide),atCell_eq θ x z hs 1 le_rfl,
    Fintype.sum_prod_type,sum_mul]
  simp only [b₂,twoLeg,mul_sum,smul_mul_assoc,mul_smul_comm,mul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm ..

theorem square_sum (hs : s ∈ Set.Icc (0:ℝ) 1) :
    square (path θ hs) x z = ∑ i : FourLeg, b₄ s i • fourLeg θ x z i := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [square,pair_sum,star_sum,sum_mul]
  simp only [b₄,fourLeg,mul_sum,smul_sum,star_smul,smul_mul_assoc,mul_smul_comm,mul_smul,
    ← starRingEnd_apply,smul_comm (intensity none z:ℂ)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm ..

end MetricPath
end FCI.Box
