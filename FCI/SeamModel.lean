module

public import FCI.SeamSite
public import FCI.SeamChange
public import FCI.SeamExtend

/-!
# Recovering the full two-orbital Hamiltonian from local coupling data
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Harmonic
variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

open Motion (strand strands)
variable {E : Operators L H}

def pieces (L H R₀ : ℕ) (μ : ℝ) : Terms L H :=
  fun x => strand (fold L H 0 (cut R₀)) x + perSite μ x

def localCost (p : HopRate) (μ ε : ℝ) :=
  4*volumeSum p.r*(p.C+p.C)+(1+|μ| *3)+ε

theorem reconstruct (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (hn : L*H = 3*N) (μ : ℝ) (t : Twist) :
    total seamUnit (pieces L H R₀ μ) t = boundedOp (truncated L H R₀ t μ N) := by
  have ha (x) : phased seamUnit x (pieces L H R₀ μ x) t =
      strand (fold L H t (cut R₀)) x + perSite μ x := by
    rw [← seam_strand hr x t]
    conv_rhs => rhs; rw [← seam_site x μ t]
    exact map_add (Flow.pull _) _ _
  rw [total]
  simp only [ha,sum_add_distrib,strands,perSite,sum_sub_distrib,← Finset.smul_sum,pair_sum,excess_sum hn]
  rw [← add_sub_assoc]
  rfl

theorem model_terms (p : HopRate) (hR : 2*(R₀:ℝ) ≤ R/16) (hr : r ≤ R/16)
    (hw : 2*(67*R) < (min L H:ℕ)) (hn : L*H = 3*N) (h : TwistedChange r ε E) (μ : ℝ) :
    ∃ Y₁, Localized (R/16) (localCost p μ ε) Y₁ ∧
      hamiltonian (physical L H N R₀ μ E) = total seamUnit Y₁ := by
  obtain ⟨Y,hy,_,he⟩ := threaded h
  have h₀ : 0 ≤ R/16 := le_trans (by positivity) hR
  refine ⟨fun x => pieces L H R₀ μ x + Y x,⟨fun x => ?_,fun x => ?_⟩,?_⟩
  · exact Supported.add (Supported.add ((cut_disk R₀ x 0).enlarge hR)
      ((site_radius x μ).enlarge h₀)) ((hy.disk x).enlarge hr)
  · exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (cut_cost p R₀ x 0) (site_cost x μ))) (hy.norm x))
  funext t
  have h₁ : 4*(R₀:ℝ) < (min L H:ℕ) := by linarith
  change boundedOp (truncated L H R₀ t μ N) + hamiltonian E t = _
  rw [← reconstruct h₁ hn μ t,he]
  simp only [total,phased,map_add,sum_add_distrib]

end Flux
end FCI.Box
