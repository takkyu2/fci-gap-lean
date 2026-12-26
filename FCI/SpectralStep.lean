module

public import FCI.ChargedWindow

/-!
# Moving the center through a small step in total form norm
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


open Flow
open scoped InnerProductSpace

theorem form_sub (A B : Module.End ℂ (Space L H)) (v : Space L H) :
    form (B-A) v = form B v - form A v := by
  rw [form,LinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  rfl

theorem Slice.test (h : Slice N η δ A c) : ∃ v : Space L H, ‖v‖ = 1 ∧ form A v ≤ c+η := by
  obtain ⟨V,_,hr,hb⟩ := h.bounds
  let i : Fin (finrank ℂ V) := ⟨0,by omega⟩
  let v := stdOrthonormalBasis ℂ V i
  have hv : ‖v.val‖ = 1 := (stdOrthonormalBasis ℂ V).norm_eq_one i
  have he := hb.upper v.val v.property
  rw [centered_val,hv,one_pow,mul_one,mul_one] at he
  refine ⟨v.val,hv,?_⟩
  change Cooling.val (boundedOp A) _ ≤ _
  linarith only [he]

theorem Slice.distance (h : Slice N η δ A c) (g : Slice N η δ B d)
    (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) : |d-c| ≤ δ/32 := by
  obtain ⟨v,hv,h₁⟩ := h.test
  obtain ⟨w,hw',h₂⟩ := g.test
  have hl := g.levels.bottom g.symm v
  have hk := h.levels.bottom h.symm w
  have hv' := (abs_le.mp (hw v)).2
  have hh := (abs_le.mp (hw w)).1
  rw [hv,one_pow,mul_one] at hl
  rw [hw',one_pow,mul_one] at hk
  rw [form_sub,hv,one_pow,mul_one] at hv'
  rw [form_sub,hw',one_pow,mul_one] at hh
  rw [abs_le]
  constructor <;> linarith only [hl,hk,hv',hh,h₁,h₂,he]

theorem Physical.next (h : Physical N η δ A P) (g : Slice N η δ B d)
    (hd : 0 < δ) (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) :
    |d - mean A P| ≤ δ/16 := by
  obtain ⟨c,hc⟩ := h.data
  have hz := h.toLowest.mean_near hc.levels
  have hf := hc.distance g he hw
  rw [abs_le] at hz hf ⊢
  constructor <;> linarith

theorem Physical.injective (h : Physical N η δ A P) (g : Physical N η δ B Q)
    (hd : 0 < δ) (he : η ≤ δ/128) (hw : Small (B-A) (δ/64)) :
    Set.InjOn Q.toEuclideanLin (LinearMap.range P.toEuclideanLin) := by
  obtain ⟨c,hc⟩ := h.data
  obtain ⟨d,hg⟩ := g.data
  have hl : c+η+δ/64 < d+δ := by linarith [(abs_le.mp (hc.distance hg he hw)).1]
  intro v hv w hw' heq
  by_contra hne
  have h₁ := h.toLowest.upper hc.levels (h.fix ((LinearMap.range P.toEuclideanLin).sub_mem hv hw'))
  have h₂ := g.toLowest.outside hg.levels (show Q.toEuclideanLin (v-w) = 0 by
    rw [map_sub,heq,sub_self])
  have h₃ := (abs_le.mp (hw (v-w))).2
  rw [form_sub] at h₃
  have hz := mul_lt_mul_of_pos_right hl (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  linarith only [h₁,h₂,h₃,hz]

end SpectralBand
end FCI.Box
