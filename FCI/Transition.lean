module

public import FCI.Moving

/-!
# Transition laws for the physical frame

The two oriented edges have opposite scalar phases. All changes of
basis independent of the transverse twist are kept explicitly.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock

theorem phase_as_skew (u v : ℂ) : areaPhase u v = Complex.exp (skew u v/2) := by
  rw [areaPhase,skew_eq]
  push_cast
  congr 1
  ring

theorem skew_rev (u v : ℂ) : skew u v = -skew v u := by
  rw [skew,skew]
  ring

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem winding_phase (hm : L*H = 3*N) (θ : Twist) (j : Site) :
    cis (-(θ.1*j.1+θ.2*j.2)/6) *
      areaPhase (twistShift L H θ) (fraction L H j)^N = 1 := by
  have h : skew (fraction L H j) (twistShift L H θ) =
      -(((θ.1*j.1+θ.2*j.2:ℝ):ℂ)*Complex.I) / ((L:ℂ)*H) := by
    rw [← skew_shift L H θ j, fraction,skew,skew,map_div₀,map_mul,map_natCast,map_natCast]
    ring
  rw [phase_as_skew,← Complex.exp_nat_mul,cis,← Complex.exp_add,skew_rev,h]
  apply Eq.trans _ Complex.exp_zero
  congr 1
  have hc : (L:ℂ)*H = 3*N := by exact_mod_cast hm
  have hn : (N:ℂ) ≠ 0 := by
    intro hz
    exact flux_ne L H (by rw [hc,hz,mul_zero])
  rw [hc]
  push_cast
  field_simp
  ring

theorem shiftX_eq (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    twistShift L H (turnX θ) = twistShift L H θ + fraction L H (0,-1) := by
  rw [show ((0,-1):Site) = -(0,1) by decide,twistShift,turnX,twistShift,fraction,offset_neg]
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne H
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  push_cast
  field_simp
  ring

theorem shiftY_eq (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    twistShift L H (turnY θ) = twistShift L H θ + fraction L H (1,0) := by
  rw [twistShift,turnY,twistShift,fraction]
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hh : (H:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne H
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  push_cast
  field_simp
  ring

omit [NeZero L] [NeZero H] in
theorem wave_same {θ η : Twist} (he : SameGrid L H θ η) (n : ℕ) :
    wave L H θ n = wave L H η n := by
  have hh (m : ℕ) (w : Points m) : measureRow L H θ m w = measureRow L H η m w := by
    induction m with
    | zero => rfl
    | succ m ih => rw [measureRow,measureRow,ih,modes,modes,he.row_eq]
  rw [wave,wave,funext (hh n)]

theorem transition (hm : L*H = 3*N) (hs : 36 < L*H) {θ η : Twist}
    (he : SameGrid L H η θ) (j : Site)
    (hu : twistShift L H η = twistShift L H θ + fraction L H j) (f : images L H 0 N) :
    moving L H N η f = cis (-(θ.1*j.1+θ.2*j.2)/6) •
      moving L H N θ (cycle L H 0 N j f) := by
  let a := cis (-(θ.1*j.1+θ.2*j.2)/6)
  let g := cycle L H 0 N j f
  have hg : moving L H N η f ∈ ground L H θ N := by
    rw [← ground_eq_of_hopping hm hs he.hopping_eq]
    exact moving_ground _ _ _ _ _
  have hf := (ground L H θ N).smul_mem a (moving_ground L H N θ g)
  suffices hh : wave L H θ N (moving L H N η f) =
      wave L H θ N (a • moving L H N θ g) from
    congrArg Subtype.val (ground_injective L H N θ (a₁ := ⟨_,hg⟩) (a₂ := ⟨_,hf⟩) hh)
  rw [map_smul,moving_wave,← wave_same he,moving_wave,hu]
  change _ = a • ((move N (twistShift L H θ) * move N (fraction L H j)) f.val)
  rw [move_mul,LinearMap.smul_apply,smul_smul,show a * _ = 1 from winding_phase hm θ j,one_smul]

theorem transitionX (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) (f : images L H 0 N) :
    moving L H N (turnX θ) f =
      cis (θ.2/6) • moving L H N θ (cycle L H 0 N (0,-1) f) := by
  simpa using transition hm hs (gridX L H θ) _ (shiftX_eq L H θ) f

theorem transitionY (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) (f : images L H 0 N) :
    moving L H N (turnY θ) f =
      cis (-θ.1/6) • moving L H N θ (cycle L H 0 N (1,0) f) := by
  simpa using transition hm hs (gridY L H θ) _ (shiftY_eq L H θ) f

end FCI.Box
