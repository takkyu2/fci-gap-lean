module

public import FCI.Bose.Net.Link
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Even cell displacements are scalar on the doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box _root_.FCI.Frame
section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {X Y T : Module.End ℂ E}

theorem invariant_two (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : X.comp Y = squareRoot • Y.comp X) (S : Submodule ℂ E)
    (h₁ : ∀ v ∈ S, X v ∈ S) (h₂ : ∀ v ∈ S, Y v ∈ S) :
    2 ∣ finrank ℂ S := by
  have he : (X.restrict h₁).comp (Y.restrict h₂) =
      squareRoot • (Y.restrict h₂).comp (X.restrict h₁) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun h v.val)
  exact square_order (det_commutator (fun _ _ h => Subtype.ext (hx (congrArg Subtype.val h)))
    (fun _ _ h => Subtype.ext (hy (congrArg Subtype.val h))) he)

theorem schur_two (hr : finrank ℂ E = 2)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : X.comp Y = squareRoot • Y.comp X)
    (ht : ∀ v, T (X v) = X (T v)) (ht' : ∀ v, T (Y v) = Y (T v)) :
    ∃ z : ℂ, ∀ v, T v = z • v := by
  have : Nontrivial E := finrank_pos_iff.mp (hr.symm ▸ (by decide : 0 < 2))
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  let S := T.eigenspace z
  have hs := invariant_two hx hy h S (fun v hv =>
    Module.End.mem_eigenspace_iff.mpr (by rw [ht,Module.End.mem_eigenspace_iff.mp hv,map_smul]))
    (fun v hv => Module.End.mem_eigenspace_iff.mpr
      (by rw [ht',Module.End.mem_eigenspace_iff.mp hv,map_smul]))
  obtain ⟨w,hw,hw'⟩ := hz.exists_hasEigenvector
  have hne : Nontrivial S := nontrivial_of_ne ⟨w,hw⟩ 0
    (fun he => hw' (congrArg Subtype.val he))
  have hp : 0 < finrank ℂ S := finrank_pos_iff.mpr hne
  have he : S = ⊤ := Submodule.eq_top_of_finrank_eq (by have := S.finrank_le; omega)
  exact ⟨z,fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ S by rw [he]; trivial)⟩


end

theorem skew_pos (i j : Site) : skew (pos i) (pos j)/2 = skew (Z i) (Z j) := by
  rw [skew_eq,skew_eq,wide_area]
  push_cast
  ring

theorem cell_sends (L H : ℕ) (t : Twist) (i : Site) : Sends L H t t (pos i) := by
  intro z j
  rw [offset,← pos_turn,skew_pos,skew_lattice,Complex.exp_int_mul_two_pi_mul_I,one_mul]

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem cell_commutes (hm : L*H = 2*N) (a b : Site) :
    Complex.exp ((N:ℂ)*(skew (pos (2 • a)) (step L H b)/2)) = 1 := by
  have h₁ : skew (pos (2 • a)) (step L H b)/2 =
      skew (Z (2 • a)) (Z (turn L H b)) / ((L:ℂ)*H) := by
    rw [← skew_pos,step,skew_double,fraction,offset,← pos_turn]
    simp only [skew,map_div₀,map_mul,map_natCast]
    push_cast
    ring
  have h₂ : wedge (2 • a) (turn L H b) = 2*wedge a (turn L H b) := by
    simp [wedge,nsmul_eq_mul]
    ring
  have he : (L:ℂ)*H = 2*N := by exact_mod_cast hm
  rw [h₁,skew_lattice,h₂,← mul_div_assoc,show
    (N:ℂ)*(↑(2*wedge a (turn L H b):ℤ) * (2*π*Complex.I)) / ((L:ℂ)*H) =
      (wedge a (turn L H b):ℤ) * (2*(π:ℂ)*Complex.I) by
        rw [div_eq_iff (flux_ne L H),he]; push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem cell_scalar (hm : L*H = 2*N) (t : Twist) (a : Site) :
    ∃ z : ℂ, ∀ v : ground L H t N, advance (cell_sends L H t (2 • a)) N v = z • v := by
  let T := advance (cell_sends L H t (2 • a)) N
  let X (b) := advance (sends_step L H t b) N
  have he (b) (v) : T (X b v) = X b (T v) := by
    have h := advance_weyl N (cell_sends L H t (2 • a)) (sends_step L H t b)
      (cell_sends L H t (2 • a)) (sends_step L H t b)
    rw [cell_commutes hm,one_smul] at h
    exact LinearMap.congr_fun h v
  have hw : (X (1,0)).comp (X (0,1)) = squareRoot • (X (0,1)).comp (X (1,0)) := by
    apply LinearMap.ext
    intro v
    apply ground_injective L H N t
    simp only [X,LinearMap.domRestrict_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      map_smul,advance_wave]
    exact congrArg (fun T : Module.End ℂ (Points N → ℂ) => T (wave L H t N v.val))
      (half_commutation hm)
  exact schur_two (ground_two hm t) (advance_injective _ _) (advance_injective _ _) hw
    (he _) (he _)


end FCI.Bose.Net
