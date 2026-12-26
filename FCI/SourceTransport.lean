module

public import FCI.SmoothDrive

/-!
# Filtering a generator by integrating its Hamiltonian derivative
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Filtering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable {Δ : ℝ} (b : Window Δ)

theorem primitive_source (H A : Obs E) (t : ℝ) :
    Complex.I • primitive H (adjointAction A H) t = A - orbit H A t := by
  have he : generator H A = -(Complex.I • adjointAction A H) := by
    rw [generator_eq,map_smul,action,action,← smul_neg,neg_sub]
  have hd : (∫ s in (0:ℝ)..t, orbit H (generator H A) s) = orbit H A t - orbit H A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => evolve_time (generator H) A s)
      ((orbit_cont ..).intervalIntegrable ..)
  rw [he,orbit_zero] at hd
  simp only [orbit,map_neg,map_smul,intervalIntegral.integral_neg,
    intervalIntegral.integral_smul] at hd
  apply neg_injective
  rw [neg_sub]
  exact hd

theorem transport_source (hd : 0 < Δ) (h : star H = H) (A : Obs E) :
    transport b H (adjointAction A H) = A - filtered b H A := by
  rw [transport,average,← integral_smul]
  have he (t) : Complex.I • (b.w t • primitive H (adjointAction A H) t) =
      b.w t • A - b.w t • orbit H A t := by
    rw [smul_comm,primitive_source,smul_sub]
  simp_rw [he]
  rw [integral_sub (b.integrable.smul_const A) (orbit_int b h A),integral_smul_const,
    b.normalized hd,one_smul]
  rfl

omit [FiniteDimensional ℂ E] in
theorem transport_scale (a : ℝ) (H A : Obs E) :
    transport b H (a • A) = a • transport b H A := by
  have he (t) : primitive H (a • A) t = a • primitive H A t := by
    simp only [primitive,orbit,← Complex.coe_smul,map_smul,intervalIntegral.integral_smul]
  simp only [transport,average,he,smul_comm (b.w _) a,integral_smul]
  exact smul_comm ..

def sourceMap (h : star H = H) : Obs E →L[ℝ] Obs E where
  toFun := transport b H
  map_add' A B := by
    apply sub_eq_iff_eq_add.mp
    simpa only [add_sub_cancel_right] using!
      (transport_sub b h (A+B) B).symm
  map_smul' a A := transport_scale b a H A
  cont := by
    refine continuous_iff_continuousAt.mpr fun A => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_id : Tendsto (fun B : Obs E => B) (𝓝 A) (𝓝 A))).mul_const b.mass)
    rw [zero_mul] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun B => ?_) ht
    rw [← transport_sub b h]
    exact primitive_mass b h _

end FCI.Flow
