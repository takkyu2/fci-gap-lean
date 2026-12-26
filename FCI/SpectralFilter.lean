module

public import FCI.Generator

/-!
# Exact commutator cancellation and vanishing across the gap
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering

variable {Δ : ℝ} (b : Window Δ)

theorem transport_comm (hd : 0 < Δ) (h : star H = H) (A : Obs E) :
    A + (H*transport b H A - transport b H A*H) = filtered b H A := by
  have he : adjointAction H (transport b H A) = filtered b H A - A := by
    rw [transport,map_smul,average,← (adjointAction H).integral_comp_comm (primitive_int b h A),
      ← integral_smul]
    refine Eq.trans ?_ (congrArg (filtered b H A - ·)
      (show (∫ t, b.w t • A) = A from by rw [integral_smul_const,b.normalized hd,one_smul]))
    rw [filtered,average,← integral_sub (orbit_int b h A) (b.integrable.smul_const A)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← map_smul,smul_comm Complex.I,← Complex.coe_smul (b.w t) (Complex.I • _),
      map_smul,Complex.coe_smul,primitive_comm,smul_sub]
  rw [← action,he]
  abel

theorem filtered_entry (h : star H = H) {u v : E} {α β : ℝ}
    (hu : H u = (α:ℂ) • u) (hv : H v = (β:ℂ) • v) (A : Obs E) :
    ⟪u,filtered b H A v⟫_ℂ = freq b.w (α-β) * ⟪u,A v⟫_ℂ := by
  have hi := orbit_int b h A
  rw [filtered,average,ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap v) u,freq,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_apply,← Complex.coe_smul,inner_smul_right,matrix_orbit h hu hv]
  ring

theorem filtered_off (h : star H = H) {u v : E} {α β : ℝ}
    (hu : H u = (α:ℂ) • u) (hv : H v = (β:ℂ) • v)
    (hg : Δ ≤ |α-β|) (A : Obs E) : ⟪u,filtered b H A v⟫_ℂ = 0 := by
  rw [filtered_entry b h hu hv,b.stop _ hg,zero_mul]

theorem filtered_on (h : star H = H) {u v : E} {α β : ℝ}
    (hu : H u = (α:ℂ) • u) (hv : H v = (β:ℂ) • v)
    (hg : |α-β| ≤ Δ/6) (A : Obs E) : ⟪u,filtered b H A v⟫_ℂ = ⟪u,A v⟫_ℂ := by
  rw [filtered_entry b h hu hv,b.pass _ hg,one_mul]

theorem filtered_sum (h : star H = H) {I : Type*} [Fintype I] (Y : I → Obs E) :
    filtered b H (∑ i, Y i) = ∑ i, filtered b H (Y i) := by
  simp only [filtered,average,orbit,map_sum,Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => orbit_int b h (Y i)

end FCI.Flow
