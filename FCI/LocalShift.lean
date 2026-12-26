module

public import FCI.Rooted

/-!
# Exact change of Bargmann centre through the periodic seam
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} [NeZero L] [NeZero H]

def land (x : Cell L H) (s : Site) := x + cellOf L H s

def seam (x : Cell L H) (s : Site) := loc (land x s) - (loc x+s)

theorem seam_phase (θ : Twist) (x k : Cell L H) (s : Site) :
    chi θ (0 : Cell L H) (seam x s) = chi θ k (seam x s) := by
  have he : cellOf L H (seam x s) = 0 := by
    rw [seam,map_sub,map_add,cellOf_loc,cellOf_loc,land,sub_self]
  obtain ⟨j,hj⟩ := resolve_eq he
  rw [show loc (0 : Cell L H) = 0 by simp [loc],zero_add] at hj
  rw [← hj]
  simp only [chi,turn,wind_cis]

def bridge (θ : Twist) (x : Cell L H) (s : Site) (w : ℂ) :=
  ((parity s:ℂ) * chi θ (0 : Cell L H) (seam x s)) * Complex.exp (exponent (Z s) w)

theorem bridge_norm (θ : Twist) (x : Cell L H) (s : Site) (w : ℂ) :
    ‖bridge θ x s w‖ = exp ((‖w+Z s‖^2-‖w‖^2)/2) := by
  have hp : ‖(parity s:ℂ)‖ = 1 := by unfold parity; split <;> simp
  have hc : ‖chi θ (0 : Cell L H) (seam x s)‖ = 1 := by simp [chi]
  rw [bridge,norm_mul,norm_mul,hp,hc,one_mul,one_mul,Complex.norm_exp,
    exponent,Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re,
    Complex.sq_norm (w+_),Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem bridge_deriv (θ : Twist) (x : Cell L H) (s : Site) (w : ℂ) :
    HasDerivAt (bridge θ x s) (conj (Z s)*bridge θ x s w) w := by
  have h := ((((hasDerivAt_id' w).const_mul (conj (Z s))).add_const
    (((‖Z s‖^2:ℝ):ℂ)/2)).cexp.const_mul ((parity s:ℂ)*chi θ (0 : Cell L H) (seam x s)))
  unfold bridge exponent
  convert h using 1
  ring

theorem row_move (θ : Twist) (x : Cell L H) (p : Orb (Cell L H)) (s : Site) (w : ℂ) :
    localRow θ x p (w+Z s) = bridge θ x s w * localRow θ (land x s) p w := by
  unfold localRow unscaled
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have ht : chi θ k (-loc x + loc p.1) * chi θ k (-s) =
      chi θ k (seam x s) * chi θ k (-loc (land x s) + loc p.1) := by
    rw [← chi_add,← chi_add]
    congr 1
    unfold seam
    abel
  rw [translate_theta,multiplier,chi_phase,bridge,exponent,seam_phase θ x k s]
  linear_combination ((√frameFloor:ℂ) * (scale L H:ℂ)^2 *
    (F (freq θ.1 k.1) (freq θ.2 k.2):ℂ)⁻¹ * (c p.2:ℂ) *
    (parity s:ℂ) * Complex.exp (conj (Z s)*w + ((‖Z s‖^2:ℝ):ℂ)/2) *
    theta p.2 (freq θ.1 k.1) (freq θ.2 k.2) w) * ht

theorem local_origin (θ : Twist) (p : Orb (Cell L H)) :
    localRow θ 0 p = row θ p := by
  funext w
  rw [localRow,row,show loc (0 : Cell L H) = 0 by simp [loc]]

theorem land_sum {M : Type*} [AddCommMonoid M] (s : Site) (f : Cell L H → M) :
    ∑ x, f (land x s) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (cellOf L H s)) f

end FCI.Box
