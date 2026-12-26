module

public import FCI.SchurThree

/-!
# Translation by three cells acts as a scalar on the physical triplet
-/

@[expose] public section
noncomputable section
open Real Module
open scoped ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

theorem skew_lattice (i j : Site) :
    skew (Z i) (Z j) = (wedge i j:ℤ) * (2*(π:ℂ)*Complex.I) := by
  rw [skew_eq,symplectic]
  push_cast
  ring

theorem cell_sends (L H : ℕ) (t : Twist) (i : Site) : Sends L H t t (Z i) := by
  intro z j
  rw [← skew,offset,skew_lattice,Complex.exp_int_mul_two_pi_mul_I,one_mul]

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem cell_commutes (hm : L*H = 3*N) (a b : Site) :
    Complex.exp ((N:ℂ)*skew (Z (3 • a)) (fraction L H b)) = 1 := by
  have h₁ : skew (Z (3 • a)) (fraction L H b) =
      skew (Z (3 • a)) (Z (turn L H b)) / ((L:ℂ)*H) := by
    simp only [fraction,offset,skew,map_div₀,map_mul,map_natCast]
    ring
  have h₂ : wedge (3 • a) (turn L H b) = 3*wedge a (turn L H b) := by
    simp [wedge,nsmul_eq_mul]
    ring
  have he : (L:ℂ)*H = 3*N := by exact_mod_cast hm
  rw [h₁,skew_lattice,h₂,← mul_div_assoc,show
    (N:ℂ)*(↑(3*wedge a (turn L H b):ℤ) * (2*π*Complex.I)) / ((L:ℂ)*H) =
      (wedge a (turn L H b):ℤ) * (2*(π:ℂ)*Complex.I) by
        rw [div_eq_iff (flux_ne L H),he]; push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem cell_scalar (hm : L*H = 3*N) (t : Twist) (a : Site) :
    ∃ z : ℂ, ∀ v : ground L H t N, advance (cell_sends L H t (3 • a)) N v = z • v := by
  let T := advance (cell_sends L H t (3 • a)) N
  let X (b) := advance (sends_fraction L H t b) N
  have he (b) (v) : T (X b v) = X b (T v) := by
    have h := advance_weyl N (cell_sends L H t (3 • a)) (sends_fraction L H t b)
      (cell_sends L H t (3 • a)) (sends_fraction L H t b)
    rw [cell_commutes hm,one_smul] at h
    exact LinearMap.congr_fun h v
  have hw : (X (1,0)).comp (X (0,1)) = cubeRoot • (X (0,1)).comp (X (1,0)) := by
    apply LinearMap.ext
    intro v
    apply ground_injective L H N t
    simp only [X,LinearMap.domRestrict_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      map_smul,advance_wave]
    exact congrArg (fun T : Module.End ℂ (Points N → ℂ) => T (wave L H t N v.val))
      (third_commutation hm)
  exact schur_three (ground_three hm t) (advance_injective _ _) (advance_injective _ _) hw
    (he _) (he _)

end FCI.Box
