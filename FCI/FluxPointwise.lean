module

public import FCI.FluxAverage
public import FCI.FluxObservable

/-!
# Calibration of the local curvature and the pointwise equal-weight observable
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

omit [NeZero L] [NeZero H] in

theorem calibrate {z : ℂ} (hs : Smooth S) (hm : avg (equalHall S) = 1/3)
    (hp : ∀ t, ∃ V : Submodule ℂ (Space L H), field S t = V.starProjection ∧ finrank ℂ V = 3)
    (hu : ∀ t ∈ Berry.cell, ‖field S t*rotation S t*field S t-z • field S t‖ ≤ b) :
    ∀ t ∈ Berry.cell, ‖equalHall S t-1/3‖ ≤ 16*b ∧
      ‖unitHall • (field S t*rotation S t*field S t)-(1/3:ℂ) • field S t‖ ≤ 16*b := by
  have he (t) (ht : t ∈ Berry.cell) : ‖equalHall S t-unitHall*z‖ ≤ 8*b := by
    obtain ⟨V,hv,hr⟩ := hp t
    have hi := hu t ht
    rw [rotation_eq,hv,← mul_sub,norm_mul]
    rw [hv] at hi
    exact mul_le_mul unit_norm ((trace_compression hr _ _).trans hi)
      (norm_nonneg _) (by norm_num)
  have hh := average_bound (equal_cont hs) he
  rw [hm,norm_sub_rev] at hh
  intro t ht
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he t ht) hh).trans_eq (by ring)),?_⟩
  let P := field S t
  let Y := P*rotation S t*P
  have heq : unitHall • Y-(1/3:ℂ) • P =
      unitHall • (Y-z • P)+(unitHall*z-1/3) • P := by
    erw [smul_sub,sub_smul (unitHall*z) (1/3:ℂ) P,mul_smul unitHall z P]; abel
  have hp' : ‖P‖ ≤ 1 := by
    obtain ⟨V,hv,_⟩ := hp t
    unfold P
    rw [hv]
    exact proj_norm V
  change ‖unitHall • Y-(1/3:ℂ) • P‖ ≤ _
  rw [heq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul unit_norm (hu t ht) (norm_nonneg _) (by norm_num))
    ((mul_le_of_le_one_right (norm_nonneg _) hp').trans hh)).trans_eq (by ring)

theorem pointwise (hs : Smooth S) (hm : avg (equalHall S) = 1/3)
    (p : Phase F (field S) δ R ε n) (w : Flat F W R M) (h : Budget L H n δ M)
    (ha : Current F W dx R M Y₁) (hb : Current F W dy R M Y₂) :
    ∀ t ∈ Berry.cell, ‖equalHall S t-1/3‖ ≤ 16*(600*M^8*ε) ∧
      ‖unitHall • (field S t*rotation S t*field S t)-(1/3:ℂ) • field S t‖ ≤ 16*(600*M^8*ε) := by
  obtain ⟨z,hz⟩ := p.uniform w h ha hb
  apply calibrate (z := z) hs hm
  · intro t
    obtain ⟨V,_,_,hv,hr,_⟩ := p.band t
    exact ⟨V,hv,hr⟩
  exact fun t ht => hz t ht _ _ (field_along hs dx t) (field_along hs dy t)

end Flux
end FCI.Box
