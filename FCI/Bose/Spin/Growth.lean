module

public import FCI.Bose.Spin.Patch

/-!
# Polynomial losses of the hopping and seam estimates at fixed aspect ratio
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box
open Box.Mesh (stepSize firstCost)
open Flow.Resolution
variable {L H N k : ℕ} {m U J δ : ℝ}

def dilation (U J : ℝ) := U^2 * (2*U^2)^2 * (J*((16*U+6)*4))

theorem growth (h : L*H = 2*N)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) :
    (L:ℝ)*H ≤ U^2*m^2 ∧ (N:ℝ) ≤ U^2*m^2 ∧ orbitals L H ≤ 2*U^2*m^2 := by
  have hv : (L:ℝ)*H ≤ U^2*m^2 := by
    rw [← mul_pow,sq]
    exact mul_le_mul hl hh (by positivity) ((Nat.cast_nonneg _).trans hl)
  have hn : (L:ℝ)*H = 2*N := by exact_mod_cast h
  rw [orbitals_eq]
  exact ⟨hv,by linarith only [hn,hv,Nat.cast_nonneg (α := ℝ) N],by linarith only [hv]⟩

theorem step_growth (h : L*H = 2*N) (hm : 1 ≤ m) (hj : 0 ≤ J)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) (hk : 0 < k) :
    stepSize L H N (entryCost J L H k)*k ≤ dilation U J*m^7 := by
  obtain ⟨_,hn,hd⟩ := growth h hl hh
  have ho := orbitals_nn L H
  have hs : 8*((L:ℝ)+H)+6 ≤ (16*U+6)*m := by linarith only [hl,hh,hm]
  rw [stepSize,firstCost,entryCost,mul_assoc,mul_assoc,mul_assoc,mul_assoc _ (4/(k:ℝ)),
    div_mul_cancel₀ _ (by positivity)]
  refine (mul_le_mul hn (mul_le_mul hd (mul_le_mul hd
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ J)) (by norm_num : (0:ℝ) ≤ 4)) (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  unfold dilation
  ring

namespace Bounds
variable (p : Bounds)

def overhead (U δ : ℝ) := 4*(2*U^2)^3*p.D*p.C*(2*duration δ)+2

theorem drift_growth (h : L*H = 2*N) (hm : 1 ≤ m) (hd : 0 < δ)
    (hl : (L:ℝ) ≤ U*m) (hh : (H:ℝ) ≤ U*m) :
    p.drift L H δ m + p.noise m ≤ p.overhead U δ*m^7*p.noise m := by
  obtain ⟨_,_,ho⟩ := growth h hl hh
  have hv := orbitals_nn L H
  have hc := p.nn
  have hn := p.nonneg
  have hz := p.noise_pos m
  have ht := duration_pos hd
  have hp : p.prefactor L H ≤ 4*(2*U^2*m^2)^3*p.D*p.C := by
    unfold prefactor
    gcongr
  have he := mul_le_mul (mul_le_mul_of_nonneg_right hp hz.le)
    (mul_le_mul_of_nonneg_right (ceil_le hm) ht.le) (by positivity) (by positivity)
  have hy := le_mul_of_one_le_left hz.le (one_le_pow₀ (n := 7) hm)
  unfold drift overhead
  linarith only [he,hy,p.noise_leak m]

end Bounds

end FCI.Bose.Spin
