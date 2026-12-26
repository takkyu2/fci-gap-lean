module

public import FCI.Spectral

/-!
# Matrix elements across the two parts of the spectrum
-/

@[expose] public section
noncomputable section
open Module Matrix
namespace FCI.Berry
open Box Level

variable {L H : ℕ} {K : Operators L H}

abbrev Ix (L H : ℕ) := Fin (finrank ℂ (Space L H))

def rateEntry {t : Twist} (ha : (K t).IsSymmetric) (d : Twist) :=
  inBasis (ha.eigenvectorBasis rfl) (current (fun u => matrixOf (K u)) d t)

def gradientEntry {t : Twist} (ha : (K t).IsSymmetric) (P : Family L H) (d : Twist) :=
  inBasis (ha.eigenvectorBasis rfl) (D d P t)

end FCI.Berry
