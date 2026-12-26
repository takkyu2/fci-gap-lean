module

public import FCI.Bose.Cycles

/-!
# A pair of anticommuting flux steps forces a doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

def squareRoot := Complex.exp (2*π*Complex.I / 2)

theorem square_order {d : ℕ} (h : squareRoot^d = 1) : 2 ∣ d := by
  rw [squareRoot,← Complex.exp_nat_mul] at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have he : (d:ℂ) = 2*(k:ℂ) := by
    apply mul_right_cancel₀ (show 2*(π:ℂ)*Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
    linear_combination 2*hk
  have hz : (d:ℤ) = 2*k := by exact_mod_cast he
  omega

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem half_commutation (hm : L*H = 2*N) :
    transport N (step L H (1,0)) * transport N (step L H (0,1)) =
    squareRoot • (transport N (step L H (0,1)) * transport N (step L H (1,0))) := by
  rw [transport_weyl,skew_steps]
  have he : (L:ℂ)*H = 2*N := by exact_mod_cast hm
  have hh : (N:ℂ)*(↑(wedge (1,0) (0,1)) * (2*π*Complex.I)/((L:ℂ)*H)) =
      2*π*Complex.I/2 := by
    rw [show wedge (1,0) (0,1) = 1 by decide, Int.cast_one, one_mul,
      ← mul_div_assoc, div_eq_div_iff (flux_ne L H) (by norm_num)]
    rw [he]
    ring
  rw [hh,squareRoot]

instance finite_images (L H : ℕ) (θ : Twist) (n : ℕ) : Module.Finite ℂ (images L H θ n) :=
  Module.Finite.map (ground L H θ n) (wave L H θ n)

def cycle (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (n : ℕ) (k : Site) :
    Module.End ℂ (images L H θ n) :=
  (transport n (step L H k)).restrict fun _ hf => (sends_step L H θ k).images hf

theorem cycle_injective (θ : Twist) (k : Site) :
    Function.Injective (cycle L H θ N k) :=
  fun _ _ h => Subtype.ext (transport_injective N (step L H k) (congrArg Subtype.val h))

theorem cycle_commutation (hm : L*H = 2*N) (θ : Twist) :
    (cycle L H θ N (1,0)).comp (cycle L H θ N (0,1)) =
    squareRoot • (cycle L H θ N (0,1)).comp (cycle L H θ N (1,0)) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact congrArg (fun T : Module.End ℂ (Points N → ℂ) => T f.val) (half_commutation hm)

theorem two_dvd (hm : L*H = 2*N) (θ : Twist) :
    2 ∣ finrank ℂ (ground L H θ N) := by
  rw [← images_finrank]
  exact square_order (det_commutator (cycle_injective θ _) (cycle_injective θ _)
    (cycle_commutation hm θ))

theorem full_of_one (hm : L*H = 2*N)
    {f : Points N → ℂ} (hf : f ∈ images L H 0 N) (hne : f ≠ 0) (θ : Twist) :
    finrank ℂ (ground L H θ N) = 2 := by
  let u := pushTwist L H θ
  have hm' : transport N u f ∈ images L H θ N := (sends_shift L H θ).images hf
  have he : transport N u f ≠ 0 := fun h => hne (transport_injective N u (h.trans (map_zero _).symm))
  have ht : Nontrivial (images L H θ N) := nontrivial_of_ne ⟨_,hm'⟩ 0
    (fun h => he (congrArg Subtype.val h))
  have hp : 0 < finrank ℂ (ground L H θ N) :=
    (images_finrank _ _ _ _).symm ▸ finrank_pos_iff.mpr ht
  have := two_dvd hm θ
  have := upper_two hm θ
  omega


end FCI.Bose
