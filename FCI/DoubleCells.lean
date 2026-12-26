module

public import FCI.NearFar

/-!
# Restoring the original integration order and the physical normalization
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Finset
namespace FCI.Box
open Fock Radial _root_.FCI.Frame

theorem mask_disk (g : ℂ → ℝ) :
    ∫ s, mask s * g s = ∫ s in closedBall (0:ℂ) 64, mask s * g s := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  rw [mem_closedBall_zero_iff] at hs
  rw [mask_zero (le_of_not_ge hs),zero_mul]

theorem mask_swap (L H : ℕ) {f : ℂ → ℂ → ℝ} (hc : Continuous (Function.uncurry f)) :
    ∫ s, mask s * (∫ x in tile L H 0, f s x) =
      ∫ x in tile L H 0, ∫ s, mask s * f s x := by
  rw [mask_disk]
  conv_rhs => arg 2; ext x; rw [mask_disk (fun s => f s x)]
  simp only [← integral_const_mul]
  apply integral_integral_swap (f := fun s x => mask s * f s x)
  rw [Measure.prod_restrict]
  exact ((mask_cont.comp continuous_fst).mul hc).continuousOn.integrableOn_compact
    ((isCompact_closedBall ..).prod (compact_tile ..))

variable {L H : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

theorem near_cells (hl : 130 ≤ L) (hh : 130 ≤ H) :
    nearDouble t v =
      pairWeight * ∑ u : Cell L H, ∫ z in tile 1 1 0, nearAt t v (z+Z (loc u)) := by
  rw [← cell_integral (nearAt_cont t v hl hh) (nearAt_move t v)]
  have hc : Continuous (Function.uncurry (fun s x => mDensity t (bn t v x) (x+s))) :=
    (afterDensity_cont t v).comp (f := fun p : ℂ × ℂ => (p.2,p.2+p.1))
      (continuous_snd.prodMk (continuous_snd.add continuous_fst))
  simp only [nearDouble,Radial.sample,repeat_norm,nearAt,localPair]
  rw [mask_swap L H hc,integral_const_mul,sq,mul_assoc]

section
omit [NeZero L] [NeZero H]

def afterPair (x : ℂ) := mContact t (bn t v x)

theorem afterPair_cont : Continuous (afterPair t v) := by
  change Continuous (fun x => mContact t (bn t v x))
  simp only [← m_energy]
  exact (energy_cont _).comp (bn_cont t v)

theorem afterPair_move (x : ℂ) (j : Site) :
    afterPair t v (x+periods L H j) = afterPair t v x := by
  simp only [afterPair,← m_energy,bn_move,energy_smul,norm_pow,wind_norm,one_pow,one_mul]

theorem afterPair_point (x : ℂ) :
    intensity none x * mContact t (bx L H t x v) = pairWeight * afterPair t v x := by
  rw [afterPair,bn,← m_energy,← m_energy,energy_smul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (env_pos _),← pow_mul,show 2*2=4 by rfl,env_four,
    intensity,mul_assoc]

end

theorem double_cells : doublePair t v =
    pairWeight * ∑ u : Cell L H, ∫ z in tile 1 1 0, afterPair t v (z+Z (loc u)) := by
  rw [double_pair_eq,← cell_integral (afterPair_cont t v) (afterPair_move t v),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (afterPair_point t v))

end FCI.Box
