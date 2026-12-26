module

public import FCI.FluxBulk
public import FCI.FixedHall

/-!
# Spectral inputs for local curvature at the end of the physical truncation path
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
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open Radius
variable {N : ℕ} {hr : 0 < r} {ℓ C₀ : ℝ}

open SpectralBand
variable {κ μ : ℝ} {R₀ : ℕ} {P₀ : FixedData κ μ δ} (p : P₀.Accuracy)

def physical (L H N R : ℕ) (μ : ℝ) (Z : Operators L H) : Operators L H :=
  fun t => truncated L H R t μ N + Z t

theorem physical_bulk (ht : P₀.Tolerance r ε) (hm : p.m₀ ≤ min L H)
    (hk : (max L H:ℕ) ≤ κ*(min L H:ℕ)) (hn : L*H = 3*N) (hR : P₀.data.R₀ ≤ R₀)
    (hw : Smooth (fun t => matrixOf (Z t)))
    (hp : ∀ t, Z (turnX t) = Z t ∧ Z (turnY t) = Z t ∧ LocalChange r ε (Z t)) :
    let K := physical L H N R₀ μ Z
    ∃ S : Family L H, OccupiedTriple N K S ∧ chern S = 1 ∧
      (∀ t (ha : (K t).IsSymmetric), Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall S t))) ∧
      Bulk N K S P₀.data.p.pos (P₀.data.p.base μ+1) (δ/2)
        (exp (-p.b*(min L H:ℕ))) (p.ρ*(min L H:ℕ)) := by
  have hl := p.size.trans hm
  have hs := P₀.large hl hn
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hf := frame_path ht hl hk hn hR hw hp h₁
  have he : (fun t => cutPath L H R₀ t μ N (Z t) 1) = physical L H N R₀ μ Z :=
    funext fun _ => cutPath_one ..
  rw [he] at hf
  obtain ⟨S,Y,hf⟩ := hf
  refine ⟨S,hf.triple,hf.flux.1,hf.fermi.rate_limit,hf.smooth,hf.path.smooth,hf.flux.2,?_,?_⟩
  · intro t
    obtain ⟨_,_,hg⟩ := P₀.data.guide (P₀.size.trans hl) hk hn
      (P₀.holes L H N hl hk hn t) hR (ht L H _ (hp t).2.2)
    have hi := hg.path.ramp_budget h₁
    rw [Flow.ramp,← Complex.coe_smul] at hi
    change Distributed _ _ (boundedOp (cutPath L H R₀ t μ N (Z t) 1)) at hi
    rw [cutPath_one] at hi
    exact hi
  · intro t
    obtain ⟨V,hV⟩ := p.all ht L H N hm hk hn t R₀ hR _ (hp t).2.2 1 h₁
    rw [cutPath_one] at hV
    exact ⟨V,hV.projector ((charge_dimension hn hs).trans_le (chargeSpace L H N).finrank_le)
      (hf.physical t).toLowest,hV⟩

end Flux
end FCI.Box
