module

public import FCI.NarrowProjection
public import FCI.FixedHall

/-!
# Physical CAR observables on the true lowest triplet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

open SpectralBand Berry Level _root_.FCI.Frame
open scoped Fin.CommRing

theorem Narrow.readout {P : Matrix (Config L H) (Config L H) ℂ}
    (h : Narrow N δ η m A T) (hd : 3 < finrank ℂ (Space L H)) (hp : Lowest A.toLinearMap P)
    (x : Cell L H) (O : EndC L H)
    (ho : O ∈ Algebra.adjoin ℂ {B | ∃ (i : Orb (Cell L H)) (z : Site),
      ‖Z z‖ ≤ m ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) ∧
      (B = LinearMap.toContinuousLinearMap (ann i) ∨
       B = LinearMap.toContinuousLinearMap (create i))}) :
    let Q := LinearMap.toContinuousLinearMap P.toEuclideanLin
    ‖Q*O*Q - ((3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) (Q*O).toLinearMap) • Q‖ ≤ η*‖O‖ := by
  dsimp only
  rw [show LinearMap.toContinuousLinearMap P.toEuclideanLin = T.starProjection from
    h.projector hd hp]
  apply h.local_bound x O
  refine adjoin_local ?_ ho
  rintro B ⟨i,z,hz,hi,hB⟩
  have hx : cellOf L H z = i.1-x := by rw [hi,add_sub_cancel_left]; rfl
  have hs : i ∈ sites (inside x m) :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sep_le hx).trans hz⟩,mem_univ _⟩
  rcases hB with rfl|rfl
  · exact car_ann hs
  · exact car_create hs

end FCI.Box
