module

public import FCI.DriverIntegral

/-!
# Orbit comparison incurs only the total filtering time
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {F G : Obs E →L[ℂ] Z}

theorem smoothen_difference (hd : 0 < δ) (n : ℕ) (hs : 0 ≤ s)
    (h : ∀ u ∈ Set.Icc (0:ℝ) (s+n*duration δ), ‖F (orbit H A u)-G (orbit K B u)‖ ≤ ε) :
    ‖F (orbit H (smoothen H δ A n) s) - G (orbit K (smoothen K δ B n) s)‖ ≤ ε := by
  induction n generalizing s with
  | zero =>
    rw [smoothen,smoothen]
    exact h s ⟨hs,by simp⟩
  | succ n ih =>
    rw [smoothen,smoothen,orbit_mean,orbit_mean]
    apply timeMean_difference (duration_pos hd)
    intro u hu
    rw [← orbit_add,← orbit_add]
    apply ih (add_nonneg hu.1 hs)
    intro v hv
    apply h v
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨hv.1,by linarith only [hv.2,hu.2]⟩

theorem driver_difference (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc (0:ℝ) (n*duration δ), ‖F (orbit H A u)-G (orbit K B u)‖ ≤ ε) :
    ‖F (driver H δ A n)-G (driver K δ B n)‖ ≤ ε*(n*duration δ) := by
  have ht := duration_pos hd
  induction n with
  | zero => simp [driver]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    have hi := ih (fun u hu => h u ⟨hu.1,hu.2.trans (le_add_of_nonneg_right ht.le)⟩)
    rw [driver,driver,map_add,map_add,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul,mul_add]
    refine (norm_add_le ..).trans (add_le_add hi (stepDriver_difference ht he ?_))
    intro s hs
    apply smoothen_difference hd n hs.1
    intro u hu
    exact h u ⟨hu.1,by linarith only [hu.2,hs.2]⟩

theorem driver_image (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc (0:ℝ) (n*duration δ), ‖F (orbit H A u)‖ ≤ ε) :
    ‖F (driver H δ A n)‖ ≤ ε*(n*duration δ) := by
  simpa only [zero_apply,sub_zero] using!
    (driver_difference (F := F) (G := 0) (H := H) (K := H) (A := A) (B := A) hd n he
      (fun u hu => by rw [zero_apply,sub_zero]; exact h u hu))

theorem driver_distance (hd : 0 < δ) (n : ℕ) (he : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc (0:ℝ) (n*duration δ), ‖orbit H A u-orbit K B u‖ ≤ ε) :
    ‖driver H δ A n-driver K δ B n‖ ≤ ε*(n*duration δ) :=
  driver_difference (F := ContinuousLinearMap.id ℂ (Obs E)) (G := ContinuousLinearMap.id ℂ (Obs E))
    hd n he h

end Resolution
end FCI.Flow
