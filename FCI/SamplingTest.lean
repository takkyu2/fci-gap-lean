module

public import FCI.AllTwists

/-!
# Direct analytic expression for the smeared two-orbital contact
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace FCI.Box
open Fock _root_.FCI.Frame

theorem continuousSample_eq {L H : ℕ} (t : Twist) (v : Space L H) :
    continuousSample t v = contact t v := by
  simp only [continuousSample,contact,density,Jets.pair,Jets.w₂,Jets.jets,iteratedDeriv_zero,
    iteratedDeriv_one]

end FCI.Box
