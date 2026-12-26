module

public import FCI.Bose.Grid
public import FCI.Transition

/-!
# Exact transition phases in the physical occupation basis
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

theorem phase_as_skew (u v : ℂ) : halfPhase u v = Complex.exp (skew u v / 2 / 2) := by
  rw [halfPhase,skew_eq]
  push_cast
  congr 1
  ring

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem winding_phase (hm : L*H = 2*N) (θ : Twist) (j : Site) :
    cis (-(θ.1*j.1+θ.2*j.2)/4) *
      halfPhase (pushTwist L H θ) (step L H j)^N = 1 := by
  have h : skew (step L H j) (pushTwist L H θ) / 2 =
      -(((θ.1*j.1+θ.2*j.2:ℝ):ℂ)*Complex.I) / ((L:ℂ)*H) := by
    rw [← skew_shift (2*L) H θ j, step,pushTwist,skew_double,fraction,skew,skew,map_mul,
      map_ofNat,map_div₀,map_mul,map_natCast,map_natCast]
    push_cast
    ring
  rw [phase_as_skew,← Complex.exp_nat_mul,cis,← Complex.exp_add,skew_rev,neg_div (2:ℂ),h]
  apply Eq.trans _ Complex.exp_zero
  congr 1
  have hc : (L:ℂ)*H = 2*N := by exact_mod_cast hm
  have hn : (N:ℂ) ≠ 0 := by
    intro hz
    exact flux_ne L H (by rw [hc,hz,mul_zero])
  rw [hc]
  push_cast
  field_simp
  ring

theorem shiftX_eq (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    pushTwist L H (turnX θ) = pushTwist L H θ + step L H (0,-1) := by
  rw [pushTwist,Box.shiftX_eq,pushTwist,step,mul_add]

theorem shiftY_eq (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    pushTwist L H (turnY θ) = pushTwist L H θ + step L H (1,0) := by
  rw [pushTwist,Box.shiftY_eq,pushTwist,step,mul_add]

theorem transition (hm : L*H = 2*N) {θ η : Twist}
    (he : SameGrid L H η θ) (j : Site)
    (hu : pushTwist L H η = pushTwist L H θ + step L H j) (f : images L H 0 N) :
    moving L H N η f = cis (-(θ.1*j.1+θ.2*j.2)/4) •
      moving L H N θ (cycle L H 0 N j f) := by
  let a := cis (-(θ.1*j.1+θ.2*j.2)/4)
  let g := cycle L H 0 N j f
  have hg : moving L H N η f ∈ ground L H θ N := by
    rw [← ground_same he N]
    exact moving_ground _ _ _ _ _
  have hf := (ground L H θ N).smul_mem a (moving_ground L H N θ g)
  suffices hh : wave L H θ N (moving L H N η f) =
      wave L H θ N (a • moving L H N θ g) from
    congrArg Subtype.val (ground_injective L H N θ (a₁ := ⟨_,hg⟩) (a₂ := ⟨_,hf⟩) hh)
  rw [map_smul,moving_wave,← wave_same he,moving_wave,hu]
  change _ = a • ((transport N (pushTwist L H θ) * transport N (step L H j)) f.val)
  rw [transport_mul,LinearMap.smul_apply,smul_smul,show a * _ = 1 from winding_phase hm θ j,one_smul]

theorem transitionX (hm : L*H = 2*N) (θ : Twist) (f : images L H 0 N) :
    moving L H N (turnX θ) f =
      cis (θ.2/4) • moving L H N θ (cycle L H 0 N (0,-1) f) := by
  simpa using transition hm (gridX L H θ) _ (shiftX_eq L H θ) f

theorem transitionY (hm : L*H = 2*N) (θ : Twist) (f : images L H 0 N) :
    moving L H N (turnY θ) f =
      cis (-θ.1/4) • moving L H N θ (cycle L H 0 N (1,0) f) := by
  simpa using transition hm (gridY L H θ) _ (shiftY_eq L H θ) f


end FCI.Bose
