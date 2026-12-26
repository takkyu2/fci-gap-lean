module

public import FCI.Cycles

/-!
# A full flux step in each direction forces a multiple of three
-/

@[expose] public section
noncomputable section
open Real Module
namespace FCI.Box
open _root_.FCI.Frame

theorem det_commutator {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y : V →ₗ[ℂ] V} {ω : ℂ}
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : X.comp Y = ω • Y.comp X) : ω ^ finrank ℂ V = 1 := by
  have h1 := LinearMap.isUnit_det X ((Module.End.isUnit_iff X).mpr
    ⟨hx, LinearMap.surjective_of_injective hx⟩)
  have h2 := LinearMap.isUnit_det Y ((Module.End.isUnit_iff Y).mpr
    ⟨hy, LinearMap.surjective_of_injective hy⟩)
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_comp,mul_comm X.det] at he
  exact mul_right_cancel₀ (mul_ne_zero h2.ne_zero h1.ne_zero) (he.symm.trans (one_mul _).symm)

def cubeRoot := Complex.exp (2*π*Complex.I / 3)

theorem cube_order {d : ℕ} (h : cubeRoot^d = 1) : 3 ∣ d := by
  rw [cubeRoot,← Complex.exp_nat_mul] at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have he : (d:ℂ) = 3*(k:ℂ) := by
    apply mul_right_cancel₀ (show 2*(π:ℂ)*Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
    linear_combination 3*hk
  have hz : (d:ℤ) = 3*k := by exact_mod_cast he
  omega

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem third_commutation (hm : L*H = 3*N) :
    move N (fraction L H (1,0)) * move N (fraction L H (0,1)) =
    cubeRoot • (move N (fraction L H (0,1)) * move N (fraction L H (1,0))) := by
  rw [move_weyl,skew_both]
  have he : (L:ℂ)*H = 3*N := by exact_mod_cast hm
  have hh : (N:ℂ)*(↑(wedge (1,0) (0,1)) * (2*π*Complex.I)/((L:ℂ)*H)) =
      2*π*Complex.I/3 := by
    rw [show wedge (1,0) (0,1) = 1 by decide, Int.cast_one, one_mul,
      ← mul_div_assoc, div_eq_div_iff (flux_ne L H) (by norm_num)]
    rw [he]
    ring
  rw [hh,cubeRoot]

instance finite_images (L H : ℕ) (θ : Twist) (n : ℕ) : Module.Finite ℂ (images L H θ n) :=
  Module.Finite.map (ground L H θ n) (wave L H θ n)

def cycle (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (n : ℕ) (k : Site) :
    Module.End ℂ (images L H θ n) :=
  (move n (fraction L H k)).restrict fun _ hf => (sends_fraction L H θ k).images hf

theorem cycle_injective (θ : Twist) (k : Site) :
    Function.Injective (cycle L H θ N k) :=
  fun _ _ h => Subtype.ext (move_injective N (fraction L H k) (congrArg Subtype.val h))

theorem cycle_commutation (hm : L*H = 3*N) (θ : Twist) :
    (cycle L H θ N (1,0)).comp (cycle L H θ N (0,1)) =
    cubeRoot • (cycle L H θ N (0,1)).comp (cycle L H θ N (1,0)) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact congrArg (fun T : Module.End ℂ (Points N → ℂ) => T f.val) (third_commutation hm)

theorem three_dvd (hm : L*H = 3*N) (θ : Twist) :
    3 ∣ finrank ℂ (ground L H θ N) := by
  rw [← images_finrank]
  exact cube_order (det_commutator (cycle_injective θ _) (cycle_injective θ _)
    (cycle_commutation hm θ))

theorem full_of_one (hm : L*H = 3*N)
    {f : Points N → ℂ} (hf : f ∈ images L H 0 N) (hne : f ≠ 0) (θ : Twist) :
    finrank ℂ (ground L H θ N) = 3 := by
  let u := twistShift L H θ
  have hm' : move N u f ∈ images L H θ N := (sends_shift L H θ).images hf
  have he : move N u f ≠ 0 := fun h => hne (move_injective N u (h.trans (map_zero _).symm))
  have ht : Nontrivial (images L H θ N) := nontrivial_of_ne ⟨_,hm'⟩ 0
    (fun h => he (congrArg Subtype.val h))
  have hp : 0 < finrank ℂ (ground L H θ N) :=
    (images_finrank _ _ _ _).symm ▸ finrank_pos_iff.mpr ht
  have := three_dvd hm θ
  have := upper_three hm θ
  omega

end FCI.Box
