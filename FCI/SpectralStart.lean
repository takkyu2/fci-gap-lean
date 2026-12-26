module

public import FCI.SpectralCarry
public import FCI.Unprojected

/-!
# Starting the finite sequence of projections at the physical parent
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


variable [NeZero L] [NeZero H] {μ : ℝ}

theorem zero_center (hp : ParentLower L H N μ (2*δ)) (hm : L*H = 3*N)
    (hs : 36 < L*H) (hd : 0 < δ) (he : η ≤ δ/128) (t : Twist)
    (h : Slice N η δ (parent L H t μ N) c) : |c - 0| ≤ δ/16 := by
  obtain ⟨v,hv,hv'⟩ := ground_unit hm t
  have h₁ := h.levels.bottom h.symm v
  rw [form,parent_kills hm hs hv μ,inner_zero_right,Complex.zero_re,hv',one_pow,mul_one] at h₁
  obtain ⟨w,_,hw⟩ := h.test
  have h₂ : 0 ≤ form (parent L H t μ N) w :=
    le_trans (by positivity) (hp.all hm hs t w)
  rw [abs_le]
  constructor <;> linarith

theorem start (hp : ParentLower L H N μ (2*δ)) (hm : L*H = 3*N)
    (hs : 36 < L*H) (h : Isolated N η δ (fun t => parent L H t μ N)) :
    CarriesFrame N η δ (fun t => parent L H t μ N) := by
  obtain ⟨T,hT⟩ := h.of_center (f := fun _ => 0) contDiff_const
    (fun t _ hc => zero_center hp hm hs h.gap h.thin t hc)
  refine ⟨T,_,(twisted_columns hm hs (basis₃ hm)).apply hT ?_⟩
  intro t
  rw [column_range hm]
  intro u hu v hv he
  by_contra hne
  obtain ⟨c,hc⟩ := (hT.physical t).data
  have hz := (abs_le.mp (zero_center hp hm hs h.gap h.thin t hc)).1
  have hl := (hT.physical t).toLowest.outside hc.levels
    (show (T t).toEuclideanLin (u-v) = 0 by rw [map_sub,he,sub_self])
  rw [form,parent_kills hm hs ((ground L H t N).sub_mem hu hv) μ,inner_zero_right,
    Complex.zero_re] at hl
  exact (mul_pos (show 0 < c+δ by linarith [h.gap])
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)).not_ge hl

end SpectralBand
end FCI.Box
