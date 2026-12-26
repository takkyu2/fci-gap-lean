module

public import FCI.HomogeneousPath

/-!
# Continuous quasi-adiabatic drives on the unit interval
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
variable {Δ C : ℝ} {Y J G : ℝ → Obs E} {Q : Obs E}

variable (b : Window Δ)
theorem transport_sub (h : star H = H) (A B : Obs E) :
    transport b H (A-B) = transport b H A - transport b H B := by
  have he (t) : primitive H (A-B) t = primitive H A t - primitive H B t := by
    simp only [primitive,Flow.orbit,map_sub]
    exact intervalIntegral.integral_sub ((orbit_cont H A).intervalIntegrable ..)
      ((orbit_cont H B).intervalIntegrable ..)
  simp only [transport,average,he,smul_sub]
  rw [integral_sub (primitive_int b h A) (primitive_int b h B),smul_sub]

theorem transport_both (hc : Continuous Y) (h : ∀ s, star (Y s) = Y s)
    (hj : Continuous J) : Continuous (fun s => transport b (Y s) (J s)) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht : Tendsto (fun t => ‖J t - J s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hj.continuousAt
  have hk : Tendsto (fun t => ‖transport b (Y t) (J s)-transport b (Y s) (J s)‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (transport_cont b hc h (J s)).continuousAt
  have hu := (ht.mul_const b.mass).add hk
  rw [zero_mul,zero_add] at hu
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transport b (Y t) (J s)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← transport_sub b (h t)]
  exact primitive_mass b (h t) _

def trim (s : ℝ) := min 1 (max 0 s)
theorem trim_mem (s : ℝ) : trim s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem trim_eq (hs : s ∈ Set.Icc (0:ℝ) 1) : trim s = s := by
  rw [trim,max_eq_right hs.1,min_eq_right hs.2]

def course (Y J : ℝ → Obs E) (s : ℝ) := transport b (Y (trim s)) (J (trim s))

omit [FiniteDimensional ℂ E] in
theorem course_eq (hs : s ∈ Set.Icc (0:ℝ) 1) : course b Y J s = transport b (Y s) (J s) := by
  rw [course,trim_eq hs]

structure Flat (Δ : ℝ) (Y J : ℝ → Obs E) : Prop where
  dif : ∀ s, HasDerivAt Y (J s) s
  cont : Continuous J
  floor : ∀ s ∈ Set.Icc (0:ℝ) 1, Floor (LinearMap.ker (Y s).toLinearMap) Δ (Y s)

namespace Flat
variable (h : Flat Δ Y J)
include h

theorem contY : Continuous Y :=
  continuous_iff_continuousAt.mpr fun s => (h.dif s).continuousAt

theorem self (hs : s ∈ Set.Icc (0:ℝ) 1) : star (J s) = J s :=
  path_congr hs (h.dif s).star (h.dif s) (fun t ht => (h.floor t ht).self)

theorem diff_comm (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, Commute Q (Y t)) : Commute Q (J s) :=
  path_congr hs ((h.dif s).const_mul Q) ((h.dif s).mul_const Q) (fun t ht => (he t ht).eq)

theorem bound : ∃ C, ∀ s ∈ Set.Icc (0:ℝ) 1, ‖J s‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.cont.norm.continuousOn
  exact ⟨C,fun s hs => hC ⟨s,hs,rfl⟩⟩

theorem driven : ∃ C, Driven (course b Y J) C := by
  obtain ⟨C,hC⟩ := h.bound
  have hc : Continuous trim := by unfold trim; fun_prop
  refine ⟨C*b.mass,transport_both b (h.contY.comp hc)
    (fun s => (h.floor _ (trim_mem s)).self) (h.cont.comp hc),
    fun s => transport_skew b (h.floor _ (trim_mem s)).self (h.self (trim_mem s)),fun s => ?_⟩
  exact (primitive_mass b (h.floor _ (trim_mem s)).self _).trans
    (mul_le_mul_of_nonneg_right (hC _ (trim_mem s)) b.mass_nn)

end Flat
end FCI.Flow
