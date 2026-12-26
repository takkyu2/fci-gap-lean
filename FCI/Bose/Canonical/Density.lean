module

public import FCI.Bose.Canonical.Contact
public import FCI.Bose.Canonical.Errors
public import FCI.Schur

/-!
# Periodic density of the symmetric contact and the normalized one-body row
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

def mass (t : Twist) (v : Full L H K) (x : ℂ) := ‖removed t v x‖^2

theorem mass_cont : Continuous (mass t v) := (removed_cont t v).norm.pow _

theorem mass_int : IntegrableOn (mass t v) (dom L H) :=
  (mass_cont ..).continuousOn.integrableOn_compact (compact_dom ..)

theorem probe_move (L H : ℕ) (x : ℂ) (j : Site) :
    probe L H t (x+periods (2*L) H j) = windPhase L H t j (small x) • probe L H t x := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,probe,probe,small_add,windPhase,mult,large_small,
    show small (periods (2*L) H j) = wind L H j by rfl,periods_pos,assay_turn]
  have hn := Complex.ofReal_ne_zero.mpr (env_pos (small x)).ne'
  field_simp

theorem basis_move (L H : ℕ) (x : ℂ) (j : Site) :
    basis L H t (x+periods (2*L) H j) = windPhase L H t j (small x) • basis L H t x := by
  funext i
  have h := (Bose.basis_section t i).rule x j
  rw [offset] at h
  rw [Pi.smul_apply,smul_eq_mul,basis,basis,small_add,windPhase,mult,large_small,
    show small (periods (2*L) H j) = wind L H j by rfl,periods_pos,h]
  have hn := Complex.ofReal_ne_zero.mpr (env_pos (small x)).ne'
  field_simp

theorem mode_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) (f : ι → ℂ) :
    mode K (a • f) = a • mode K f := by
  simp only [mode,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

theorem removed_move (x : ℂ) (j : Site) :
    removed t v (x+periods (2*L) H j) = windPhase L H t j (small x)^2 • removed t v x := by
  rw [removed,hitAt,pair_apply,probe_move,mode_scale,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,removed,hitAt,pair_apply,sq,mul_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem mass_move (x : ℂ) (j : Site) : mass t v (x+periods (2*L) H j) = mass t v x := by
  rw [mass,removed_move,norm_smul,norm_pow,wind_norm,one_pow,one_mul,mass]

variable [NeZero L] [NeZero H]

theorem bound_removed : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖removed t v z‖ ≤ M := by
  refine periodic_bound (2*L) H (removed_cont t v).norm (fun z j => ?_)
  rw [removed_move,norm_smul,norm_pow,wind_norm,one_pow,one_mul]


end FCI.Bose.Canonical
