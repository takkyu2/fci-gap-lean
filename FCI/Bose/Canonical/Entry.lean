module

public import FCI.Bose.Canonical.Blocks

/-!
# Transporting the derivative rows into the attenuated Fourier basis
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)

def jetEntry (t : Twist) (x : ℂ) (j : ℕ) (k : SiteId L H) :=
  (j.factorial:ℂ)⁻¹ * basisJet t x j k

def physEntry (t : Twist) (x : ℂ) (j : ℕ) (k : SiteId L H) :=
  (j.factorial:ℂ)⁻¹ * physicalJet t x j k

theorem uJet_mode (x : ℂ) (j : ℕ) :
    uJet L H K t x j = mode K (physEntry t x j) := by
  rw [uJet,dressed,← mode_scale]
  rfl

theorem entry_sum (x : ℂ) (j : ℕ) (k : SiteId L H) :
    physEntry t x j k = ∑ i, (Bose.shrink t i:ℂ) * jetEntry t x j i * packet t i k := by
  have he (z : ℂ) : slide x (physical t k) z =
      ∑ i, ((Bose.shrink t i:ℂ) * packet t i k) • slide x (basisRow t i) z := by
    simp only [slide,physical,Bose.row_decomp,basisRow,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  change tay (slide x (physical t k)) j = _
  rw [funext he,tay_sum_fin (f := fun i z => ((Bose.shrink t i:ℂ) * packet t i k) •
    slide x (basisRow t i) z) (fun i _ => (slide_diff (basis_diff t i) x).const_smul ((Bose.shrink t i:ℂ) * packet t i k))]
  refine sum_congr rfl fun i _ => ?_
  rw [tay_const (slide_diff (basis_diff t i) x),tay,smul_eq_mul,smul_eq_mul,jetEntry,basisJet]
  ring

theorem jetEntry_inner (x : ℂ) (i j : ℕ) :
    ∑ k : SiteId L H, jetEntry t x i k * conj (jetEntry t x j k) =
      ((i.factorial:ℂ)*(j.factorial:ℂ))⁻¹ * overlapJet L H t x x i j := by
  simp only [jetEntry,map_mul,map_inv₀,map_natCast,overlapJet,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_inv_rev]; ring

theorem jetEntry_error [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (i j : ℕ) :
    ‖(∑ k : SiteId L H, jetEntry t x i k * conj (jetEntry t x j k)) - approxJet i j‖ ≤
      windingError (m/2) i j := by
  have h := overlap_error hl hh t x x i j
  simp only [carrier_self,sub_self,JetSeries.coeff_zero,one_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,exp_zero,mul_one] at h
  push_cast at h
  rw [jetEntry_inner,scale_diag,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h
  rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))

theorem uJet_gram {ι : Type*} [Fintype ι] [NeZero L] [NeZero H]
    (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack (m/2) ε) (x : ℂ)
    (n : ι → ℕ) (hn : Function.Injective n) (hb : ∀ i, n i ≤ 9)
    (hc : Fintype.card ι ≤ 10) (w : ι → Full L H K) :
    gramCost (fun i => physEntry (L := L) (H := H) t x (n i)) w ≤
      ∑ i, (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2 := by
  have heq : gramCost (fun i => physEntry (L := L) (H := H) t x (n i)) w =
      gramCost (fun i (k : SiteId L H) => (Bose.shrink t k:ℂ)*jetEntry t x (n i) k) w := by
    simp only [gramCost,entry_sum,ortho_split]
  rw [heq]
  refine (gramCost_le (fun i (k : SiteId L H) => jetEntry t x (n i) k)
    (Bose.shrink t) (fun _ => (Bose.damping_sq _).2) w).trans (small_gram _ n hn w he hc ?_)
  exact fun i j => (jetEntry_error t hl hh x _ _).trans (hm _ (hb i) _ (hb j))

end FCI.Bose.Canonical
