module

public import FCI.Bose.Fourier

/-!
# The canonical overlap as a sum over the actual oblique winding lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable [NeZero L] [NeZero H] {N n : ℕ} {θ : Twist} {ψ : Space L H}

def imageTerm (L H : ℕ) (t : Twist) (j : Site) (z w : ℂ) :=
  Complex.exp (z*conj (w+pos (turn L H j))/2) / conj (seam t L H j w)

theorem seam_nonzero (L H : ℕ) (t : Twist) (j : Site) (w : ℂ) : seam t L H j w ≠ 0 :=
  norm_pos_iff.mp (by rw [seam_norm]; positivity)

omit [NeZero L] [NeZero H] in
theorem period_coherentSeed (t : Twist) (j : Site) (z w : ℂ) (k : Cell L H) :
    coherentSeed (freq t.1 k.1) (freq t.2 k.2) (turn L H j) w z = imageTerm L H t j z w := by
  let d := turn L H j
  let p := _root_.FCI.Frame.phase (freq t.1 k.1) (freq t.2 k.2) d
  have hp : p * conj p = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖p‖ = 1 from phase_norm ..]
    norm_num
  rw [imageTerm,eq_div_iff (by simpa using seam_nonzero L H t j w),
    ← seam_common t k,coherentSeed,blochTerm,gaussian,multiplier,map_mul,← Complex.exp_conj]
  change p * _ * _ * (conj p * _) = _
  rw [show ∀ a b c : ℂ, p*a*b*(conj p*c)=a*b*c from fun a b c => by
    linear_combination a*b*c*hp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [expo,map_add,map_mul,starRingEnd_self_apply,map_div₀,Complex.conj_ofReal,map_ofNat]
  ring

theorem coherentSeed_off (t : Twist) (s : Site) (z w : ℂ) (hs : s ∉ Set.range (turn L H)) :
    (scale L H:ℂ)^2 * ∑ k : Cell L H, coherentSeed (freq t.1 k.1) (freq t.2 k.2) s w z = 0 := by
  have hn : cellOf L H (-s) ≠ 0 := by
    intro h
    rw [map_neg,neg_eq_zero] at h
    obtain ⟨j,hj⟩ := resolve_eq h
    rw [show loc (0 : Cell L H) = 0 by simp [loc],zero_add] at hj
    exact hs ⟨j,hj⟩
  have h0 : lump L H t (-s) = 0 := norm_eq_zero.mp (by rw [lump_norm,ite_eq_right hn])
  simp only [coherentSeed,blochTerm,chi_phase,← sum_mul,← mul_sum]
  unfold lump at h0
  linear_combination (parity s:ℂ) * gaussian (pos s) z *
    Complex.exp ((z-pos s)*conj w/2) * h0

theorem gram_images (t : Twist) (z w : ℂ) :
    HasSum (fun j => imageTerm L H t j z w)
      (∑ i : Orb (Cell L H), basisRow t i z * conj (basisRow t i w)) := by
  rw [basis_gram]
  have hh := (hasSum_sum (s := univ) fun k (_ : k ∈ (univ : Finset (Cell L H))) =>
    (coherentSeed_sum (freq t.1 k.1) (freq t.2 k.2) w z).hasSum).mul_left ((scale L H:ℂ)^2)
  have ht := ((turn_inj L H).hasSum_iff (fun s hs => coherentSeed_off t s z w hs)).mpr hh
  apply ht.congr_fun
  intro j
  simp only [Function.comp_apply,period_coherentSeed t j z w,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Cell L H) = L*H by simp [Cell],Nat.cast_mul,← mul_assoc,
    scale_sq,one_mul]


end FCI.Bose
