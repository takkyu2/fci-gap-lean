module

public import FCI.TorusDecay
public import FCI.Symbol

/-!
# Exponential Fourier budgets on a twisted box

All winding contributions are included before taking absolute values.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame Harmonic

variable {L H : ℕ} [NeZero L] [NeZero H]

def lump (L H : ℕ) (θ : Twist) (s : Site) :=
  (scale L H:ℂ)^2 * ∑ k : Cell L H, chi θ k s

theorem lump_norm (θ : Twist) (s : Site) :
    ‖lump L H θ s‖ = if cellOf L H s = 0 then 1 else 0 := by
  let x := cellOf L H s
  let j := wind L H s
  have he : loc x + turn L H j = s := resolve _ _ _
  have ht (k : Cell L H) : chi θ k s =
      chi θ k (loc x) * chi θ (0 : Cell L H) (turn L H j) := by
    rw [← he,chi_add]
    simp only [chi,turn,wind_cis]
  have hz : loc x = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_,fun h => by simp [h,loc]⟩
    rw [← cellOf_loc x,h,map_zero]
  have hc : ‖chi θ (0 : Cell L H) (turn L H j)‖ = 1 := by simp [chi]
  simp_rw [lump,ht]
  rw [← sum_mul,chi_sum θ _ (by simp [loc]) (by simp [loc]),← mul_assoc,norm_mul,hc]
  simp only [hz,← show x = cellOf L H s from rfl]
  split <;> simp [scale_sq]

def momentum (θ : Twist) (k : Cell L H) := (freq θ.1 k.1,freq θ.2 k.2)

def entry (θ : Twist) (f : Twist → ℂ) (x y : Cell L H) :=
  (scale L H:ℂ)^2 * ∑ k : Cell L H, chi θ k (-loc x+loc y) * f (momentum θ k)

omit [NeZero L] [NeZero H] in
theorem char_at (θ : Twist) (k : Cell L H) (z : Site) :
    character z (momentum θ k) = chi θ k (-z) := by
  rw [momentum,character,linear_apply,chi,← cis_add,cis]
  simp only [Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring_nf

omit [NeZero L] [NeZero H] in
theorem entry_series {r : ℝ} {f : Twist → ℂ} {a : Site → ℂ}
    (h : Expands r f a) (θ : Twist) (x y : Cell L H) :
    HasSum (fun z => lump L H θ (-loc x+loc y+-z) * a z) (entry θ f x y) := by
  have he := (hasSum_sum (s := univ) fun k (_ : k ∈ univ) =>
    (h.value (momentum θ (k : Cell L H))).mul_left (chi θ k (-loc x+loc y))).mul_left
      ((scale L H:ℂ)^2)
  simp only [entry,lump,char_at,chi_add,sum_mul,mul_assoc] at he ⊢
  exact he

theorem entry_decay {r C : ℝ} {f : Twist → ℂ} (hr : 0 ≤ r) (h : Budget r C f)
    (θ : Twist) (x y : Cell L H) :
    ‖entry θ f x y‖ ≤ decay (r/2) x y * C := by
  obtain ⟨a,ha,hC⟩ := h
  have ht := entry_series ha θ x y
  rw [← ht.tsum_eq]
  apply (norm_tsum_le_tsum_norm ht.summable.norm).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hC (decay_pos _ _ _).le)
  rw [mass,← tsum_mul_left]
  apply ht.summable.norm.tsum_le_tsum _ (ha.finite.mul_left _)
  intro z
  rw [norm_mul,lump_norm,Harmonic.cost,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split
  next hz =>
    rw [map_add,map_add,map_neg,cellOf_loc,cellOf_loc,map_neg,← sub_eq_add_neg,
      sub_eq_zero] at hz
    have hd := (sep_le (x := x) (y := y) (u := z) (by rw [← hz]; abel)).trans (norm_radius z)
    rw [decay,weight,← exp_add,one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hd hr]
  next => exact mul_nonneg (decay_pos _ _ _).le (weight_pos _ _).le

end FCI.Box
