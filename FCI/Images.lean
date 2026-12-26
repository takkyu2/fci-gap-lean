module

public import FCI.BlochFrame

/-!
# All windings of the coherent Gram matrix
-/

@[expose] public section
noncomputable section
open Finset Matrix Real
open scoped ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

def imageTerm (L H : ℕ) (t : Twist) (j : Site) (z w : ℂ) :=
  Complex.exp (z*conj (w+periods L H j)) / conj (twistFactor t L H j w)

theorem twistFactor_ne (L H : ℕ) (t : Twist) (j : Site) (w : ℂ) :
    twistFactor t L H j w ≠ 0 :=
  norm_pos_iff.mp (by rw [twist_norm]; positivity)

omit [NeZero L] [NeZero H] in
theorem period_seed (t : Twist) (j : Site) (z w : ℂ) (k : Cell L H) :
    _root_.FCI.Frame.seed (freq t.1 k.1) (freq t.2 k.2) (turn L H j) w z = imageTerm L H t j z w := by
  let d := turn L H j
  let p := _root_.FCI.Frame.phase (freq t.1 k.1) (freq t.2 k.2) d
  have hp : p * conj p = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖p‖ = 1 from phase_norm ..]
    norm_num
  rw [imageTerm,eq_div_iff (by simpa using twistFactor_ne L H t j w),periods_pos,
    ← common_multiplier t k,_root_.FCI.Frame.seed,_root_.FCI.Frame.wave,multiplier,map_mul,← Complex.exp_conj]
  change p * _ * _ * (conj p * _) = _
  rw [show ∀ a b c : ℂ, p*a*b*(conj p*c)=a*b*c from fun a b c => by
    linear_combination a*b*c*hp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [expo,map_add,map_mul,starRingEnd_self_apply,map_div₀,Complex.conj_ofReal,map_ofNat]
  ring

theorem turn_inj (L H : ℕ) [NeZero L] [NeZero H] : Function.Injective (turn L H) :=
  fun _ _ he => periods_injective L H (congrArg Z he)

theorem seed_off (t : Twist) (s : Site) (z w : ℂ) (hs : s ∉ Set.range (turn L H)) :
    (scale L H:ℂ)^2 * ∑ k : Cell L H, _root_.FCI.Frame.seed (freq t.1 k.1) (freq t.2 k.2) s w z = 0 := by
  have hn : cellOf L H (-s) ≠ 0 := by
    intro h
    rw [map_neg,neg_eq_zero] at h
    obtain ⟨j,hj⟩ := resolve_eq h
    rw [show loc (0 : Cell L H) = 0 by simp [loc],zero_add] at hj
    exact hs ⟨j,hj⟩
  have h0 : lump L H t (-s) = 0 := norm_eq_zero.mp (by rw [lump_norm,ite_eq_right hn])
  simp only [_root_.FCI.Frame.seed,_root_.FCI.Frame.wave,chi_phase,← sum_mul,← mul_sum]
  unfold lump at h0
  linear_combination (parity s:ℂ) * Complex.exp (expo (Z s) z) *
    Complex.exp ((z-Z s)*conj w) * h0

theorem gram_images (t : Twist) (z w : ℂ) :
    HasSum (fun j => imageTerm L H t j z w)
      (∑ i : Orb (Cell L H), basisRow t i z * conj (basisRow t i w)) := by
  rw [basis_gram]
  have hh := (hasSum_sum (s := univ) fun k (_ : k ∈ (univ : Finset (Cell L H))) =>
    (seed_sum (freq t.1 k.1) (freq t.2 k.2) w z).hasSum).mul_left ((scale L H:ℂ)^2)
  have ht := ((turn_inj L H).hasSum_iff (fun s hs => seed_off t s z w hs)).mpr hh
  apply ht.congr_fun
  intro j
  simp only [Function.comp_apply,period_seed t j z w,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Cell L H) = L*H by simp [Cell],Nat.cast_mul,← mul_assoc,
    scale_sq,one_mul]

end FCI.Box
