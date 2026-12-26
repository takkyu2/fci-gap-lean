module

public import FCI.VariationEstimate
public import FCI.Separated
public import FCI.SourceTransport
public import FCI.BracketCompression

/-!
# Action of an exact spectral filter on the narrow occupied band
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

include g

theorem separated : Separated V (δ/2) H := by
  intro x hx h₁ y hy h₂
  have hi := g.band.upper x hx
  have ho := g.band.outside y hy
  rw [centered_val,h₁,one_pow,mul_one,mul_one] at hi
  rw [centered_val,h₂,one_pow,mul_one,mul_one] at ho
  linarith only [hi,ho,g.thin,g.positive]

theorem within (hu : u ∈ V) (hn : ‖u‖ = 1) (he : H u = (α:ℂ) • u) :
    |α-c| ≤ ε := by
  have hi := g.band.upper u hu
  have hl := g.band.lower u
  rw [centered_val,hn,one_pow,mul_one,mul_one,eigen_val he hn] at hi hl
  exact abs_le.mpr ⟨hl,hi⟩

theorem inside_filter (A : Obs E) (hu : u ∈ V) (hv : v ∈ V) :
    ⟪u,filtered w H A v⟫_ℂ = ⟪u,A v⟫_ℂ := by
  obtain ⟨U,a,x,rfl,hx⟩ := g.stable.expand g.self hu
  obtain ⟨T,d,y,rfl,hy⟩ := g.stable.expand g.self hv
  simp only [sum_inner,map_sum,inner_smul_left,map_smul,inner_sum,inner_smul_right]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hx' := abs_le.mp (within g (hx i).1 (hx i).2.1 (hx i).2.2)
  have hy' := abs_le.mp (within g (hy j).1 (hy j).2.1 (hy j).2.2)
  have hh : |x i - y j| ≤ δ/2/6 := abs_le.mpr (by constructor <;>
    linarith only [hx'.1,hx'.2,hy'.1,hy'.2,g.thin,g.positive])
  rw [filtered_on w g.self (hx i).2.2 (hy j).2.2 hh]

theorem keep_filter (A : Obs E) :
    V.starProjection * filtered w H A * V.starProjection = V.starProjection*A*V.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_left ℂ (fun u => ?_)
  have hs := to_symm (proj_star V)
  have hi (x : E) : ⟪u,V.starProjection x⟫_ℂ = ⟪V.starProjection u,x⟫_ℂ := (hs u x).symm
  simp only [mul_apply_eq_comp,hi]
  exact inside_filter w g A (V.starProjection_apply_mem _) (V.starProjection_apply_mem _)

end FCI.Switch
