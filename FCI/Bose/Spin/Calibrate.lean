module

public import FCI.Bose.Spin.Bulk

/-!
# Fixing the doublet curvature by its exact average
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Berry
open Box.Flux ( unitHall unit_norm average_bound)

section
variable {L H : ℕ} {S : Family L H}

theorem equal_cont (hs : Smooth S) : Continuous (Bose.equalHall S) := by
  have ha := hs.deriv dx
  have hb := hs.deriv dy
  have hc : Smooth (fun t => Berry.D dx S t * Berry.D dy S t -
      Berry.D dy S t * Berry.D dx S t) :=
    fun i j => ((ha.mul hb) i j).sub ((hb.mul ha) i j)
  exact continuous_const.mul ((hs.mul hc).tr.continuous)
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open scoped InnerProductSpace
omit [NeZero L] [NeZero H]

theorem trace_two (ht : finrank ℂ V = 2) : tr2 V.starProjection = 1 := by
  have he : tr2 V.starProjection = mean2 V 1 := by
    change _ = tr2 (V.starProjection*1)
    rw [mul_one]
  rw [he,mean2_sum]
  have hi (i) : ⟪((stdOrthonormalBasis ℂ V) i).val,
      (1 : EndC L H) ((stdOrthonormalBasis ℂ V) i).val⟫_ℂ = 1 := by
    rw [one_apply_eq_self,inner_self_eq_norm_sq_to_K]
    have hn : ‖((stdOrthonormalBasis ℂ V) i).val‖ = 1 := (stdOrthonormalBasis ℂ V).norm_eq_one _
    rw [hn]
    simp
  simp only [hi,sum_const,card_univ,Fintype.card_fin,ht]
  norm_num

theorem trace_compression (ht : finrank ℂ V = 2) (A : EndC L H) (z : ℂ) :
    ‖tr2 (V.starProjection*A)-z‖ ≤ ‖V.starProjection*A*V.starProjection-z • V.starProjection‖ := by
  have he := tr2_norm ht (V.starProjection*A*V.starProjection-z • V.starProjection)
  rw [mul_sub,mul_smul_comm,projection_sq,← mul_assoc,← mul_assoc,projection_sq,map_sub,
    cyclic (V.starProjection*A),← mul_assoc,projection_sq,map_smul,smul_eq_mul,trace_two ht,mul_one] at he
  exact he

theorem rotation_eq (S : Family L H) (t : Twist) :
    Bose.equalHall S t = unitHall * tr2 (field S t * Box.Flux.rotation S t) := by
  rw [field,Box.Flux.rotation,Resolution.bracket,← act_mul,← act_mul,← map_sub,← act_mul,act_trace,
    Bose.equalHall,curvature,unitHall]
  push_cast
  ring
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

omit [NeZero L] [NeZero H] in

theorem calibrate {z : ℂ} (hs : Smooth S) (hm : avg (Bose.equalHall S) = 1/2)
    (hp : ∀ t, ∃ V : Submodule ℂ (Space L H), field S t = V.starProjection ∧ finrank ℂ V = 2)
    (hu : ∀ t ∈ Berry.cell, ‖field S t*Box.Flux.rotation S t*field S t-z • field S t‖ ≤ b) :
    ∀ t ∈ Berry.cell, ‖Bose.equalHall S t-1/2‖ ≤ 16*b ∧
      ‖unitHall • (field S t*Box.Flux.rotation S t*field S t)-(1/2:ℂ) • field S t‖ ≤ 16*b := by
  have he (t) (ht : t ∈ Berry.cell) : ‖Bose.equalHall S t-unitHall*z‖ ≤ 8*b := by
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
  let Y := P*Box.Flux.rotation S t*P
  have heq : unitHall • Y-(1/2:ℂ) • P =
      unitHall • (Y-z • P)+(unitHall*z-1/2) • P := by
    erw [smul_sub,sub_smul (unitHall*z) (1/2:ℂ) P,mul_smul unitHall z P]; abel
  have hp' : ‖P‖ ≤ 1 := by
    obtain ⟨V,hv,_⟩ := hp t
    unfold P
    rw [hv]
    exact proj_norm V
  change ‖unitHall • Y-(1/2:ℂ) • P‖ ≤ _
  rw [heq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul unit_norm (hu t ht) (norm_nonneg _) (by norm_num))
    ((mul_le_of_le_one_right (norm_nonneg _) hp').trans hh)).trans_eq (by ring)

theorem pointwise (hs : Smooth S) (hm : avg (Bose.equalHall S) = 1/2)
    (p : Phase F (field S) δ R ε n) (w : Flat F W R M) (h : Budget L H n δ M)
    (ha : Current F W dx R M Y₁) (hb : Current F W dy R M Y₂) :
    ∀ t ∈ Berry.cell, ‖Bose.equalHall S t-1/2‖ ≤ 16*(600*M^8*ε) ∧
      ‖unitHall • (field S t*Box.Flux.rotation S t*field S t)-(1/2:ℂ) • field S t‖ ≤ 16*(600*M^8*ε) := by
  obtain ⟨z,hz⟩ := p.uniform w h ha hb
  apply calibrate (z := z) hs hm
  · intro t
    obtain ⟨V,_,_,hv,hr,_⟩ := p.band t
    exact ⟨V,hv,hr⟩
  exact fun t ht => hz t ht _ _ (field_along hs dx t) (field_along hs dy t)
end

end Response

end FCI.Bose.Spin
