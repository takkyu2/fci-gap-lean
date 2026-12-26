module

public import FCI.Bose.Cert.Three
public import FCI.Bose.Cert.Sound
public import FCI.Bose.Cert.D17
import Mathlib.Tactic.IntervalCases

/-!
# The symmetric contact certificate for three and four particles
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

theorem all_four {d : Nat} (hu : d ≤ 17) : nonnegative d := by
  interval_cases d
  · exact sound checked0
  · exact sound checked1
  · exact sound checked2
  · exact sound checked3
  · exact sound checked4
  · exact sound checked5
  · exact sound checked6
  · exact sound checked7
  · exact sound checked8
  · exact sound checked9
  · exact sound checked10
  · exact sound checked11
  · exact sound checked12
  · exact sound checked13
  · exact sound checked14
  · exact sound checked15
  · exact sound checked16
  · exact sound checked17

theorem certificate :
    legal rows = true ∧ 1000 * etaNum rows < (601 : Int) * (den^2 : Nat) ∧
    (∀ z ∈ ([0,2,3,4,5,6,7,8,9,10,11] : List Nat),
      10^12 * margin rows z ≥ (2724693 : Int) * threeDen) ∧
    (∀ d ≤ 17, ∀ x, admissible d x → 0 ≤ form (dim d) (four rows d) x) :=
  ⟨valid,price,three_margins,fun _ hd => all_four hd⟩

end FCI.EvenCert
