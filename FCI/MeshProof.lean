module

public import FCI.MeshFlux

/-!
# A mesh estimate on the original two-orbital triplet
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box.Mesh

variable {L H N k : ℕ} [NeZero L] [NeZero H] [NeZero k] {ε : ℝ}
    {A : EndC L H} {t : Twist}

def Carries {s u : Twist} {a : ℂ} (h : Sends L H s u a) (N : ℕ) (A : EndC L H) (ε : ℝ) :=
  Link (E := ↥(ground L H s N)) (F := ↥(ground L H u N))
    (readout (ground L H s N) A) (readout (ground L H u N) A) (advance h N) ε

theorem indistinguishable (hm : L*H = 3*N) (ha : star A = A) (he : 0 < ε)
    (hx : ∀ p : Cell k k, Carries (east t p) N A ε)
    (hy : ∀ p : Cell k k, Carries (north t p) N A ε)
    {v : Space L H} (hv : v ∈ ground L H t N) :
    |deviation (ground L H t N) v A| ≤ 20000*k*ε*‖v‖^2 := by
  have hw := (physical k hm t).spread
    (C := fun p => readout (ground L H (point t p) N) A)
    (fun _ => readout_symmetric ha _) (fun _ => ground_three hm _) he hx hy
  have hu : v ∈ ground L H (point t (0 : Cell k k)) N := by rw [point_zero]; exact hv
  simpa only [point_zero] using centered ha (ground_three hm _) hw hu

end FCI.Box.Mesh
