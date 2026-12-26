module

public import FCI.Bose.Arc.RampCost
public import FCI.CarriedBand
public import FCI.TimeFilter

/-!
# Exact transport of the ground space across a short chord
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Flow Cooling Filtering
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U H K A W : Obs E} {Δ : ℝ} {V T : Submodule ℂ E} {v : E}

theorem rotate_close (b : Filtering.Window Δ) (h : Floor V Δ H) (w : star W = W)
    (he : ‖W‖*b.mass ≤ Δ/8) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖Flow.rotate b H W t - H‖ ≤ Δ/8 := by
  have hh := h.lipschitz b w t 0
  rw [rotate_init b h.self w,sub_zero,abs_of_nonneg ht.1] at hh
  exact hh.trans ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) b.mass_nn) ht.2).trans he)

theorem chord_stable (b : Filtering.Window Δ) (h : Floor V Δ H) (w : star W = W)
    (he : ‖W‖*b.mass ≤ Δ/8) : Stable V (Flow.rotate b H W 1) := by
  have hi : Separated V (5*Δ/4) H := by
    intro u hu _ v hv hn
    have hf := h.lower v hv
    rw [hn] at hf
    rw [h.val_zero hu]
    linarith [h.pos]
  exact rotate_stable b h.pos h.self w h.stable zero_le_one fun t ht =>
    hi.move (rotate_close b h w he ⟨ht.1,ht.2.le⟩)

theorem lands (h : Floor V Δ H) (g : Floor T Δ K) (hu : U ∈ unitary (Obs E))
    (hs : Stable V (Flow.pull U K)) (he : ‖Flow.pull U K - H‖ ≤ Δ/8) (hv : v ∈ V) :
    K (U v) = 0 := by
  let w := Flow.pull U K v
  have hw : w ∈ V := hs v hv
  have hh : U w = K (U v) := by
    unfold w
    rw [Flow.pull_apply,mul_assoc,mul_apply_eq_comp,unit_inverse hu,mul_apply_eq_comp]
  have ho : U w ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hm
    rw [hh,← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      g.self,g.zero u hm,inner_zero_left]
  have hb := g.lower _ ho
  rw [unit_vec hu,← Flow.pull_val] at hb
  have hc := val_bound (Flow.pull U K-H) w
  rw [val_sub,h.val_zero hw,sub_zero] at hc
  have hp := hb.trans ((le_abs_self _).trans (hc.trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))))
  have hz : w = 0 := by
    by_contra hn
    exact (not_lt.mpr hp) (mul_lt_mul_of_pos_right (by linarith [h.pos])
      (pow_pos (norm_pos_iff.mpr hn) 2))
  rw [← hh,hz,map_zero]

theorem chord (b : Filtering.Window Δ) (h : Floor V Δ H) (g : Floor T Δ K)
    (he : ‖K-H‖*b.mass ≤ Δ/8) (hv : v ∈ V) : K (track b H (K-H) 1 v) = 0 := by
  have w : star (K-H) = K-H := by rw [star_sub,g.self,h.self]
  have hu := track_unit b h.self w 1
  have hi := chord_stable b h w he
  have hj := rotate_close b h w he (Set.right_mem_Icc.mpr zero_le_one)
  have hk : ramp H (K-H) 1 = K := by rw [ramp,one_smul,add_sub_cancel]
  rw [Flow.rotate,hk] at hi hj
  exact lands h g hu hi hj hv

end FCI.Bose.Canonical.Arc
