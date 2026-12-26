module

public import FCI.ShellTest

/-!
# The strictly local dual estimate for holes

The reference is an orthonormal average over the three exact zero modes
at filling one third. The hypothesis involves only bounded local tests
and vectors of one definite, smaller particle number.
-/

@[expose] public section
noncomputable section
open Finset Module
namespace FCI.Box
open Cooling Fock Screen

variable {L H : ℕ}

def expectation (v : Space L H) : EndC L H →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Cooling.val A v
      map_add' := fun A B => val_add A B v
      map_smul' := fun r A => by rw [← Complex.coe_smul]; exact val_smul r A v }

variable {V : Submodule ℂ (Space L H)} {B : EndC L H}

def thirdMean (V : Submodule ℂ (Space L H)) : EndC L H →L[ℝ] ℝ :=
  (3:ℝ)⁻¹ • ∑ i : Fin (finrank ℂ V), expectation ((stdOrthonormalBasis ℂ V) i).val

theorem Kills.mean (h : Kills V B) : thirdMean V B = 0 := by
  rw [thirdMean,smul_apply,sum_apply]
  suffices ∀ w ∈ V, expectation w B = 0 by
    rw [sum_eq_zero (fun _ _ => this _ (Subtype.property _)),smul_zero]
  intro w hw
  change Cooling.val B w = 0
  rw [Cooling.val,h w hw,inner_zero_right,Complex.zero_re]

theorem thirdMean_one (hd : finrank ℂ V = 3) : thirdMean V 1 = 1 := by
  have hu (i : Fin (finrank ℂ V)) :
      expectation ((stdOrthonormalBasis ℂ V) i).val 1 = 1 := by
    rw [show expectation _ 1 = _ from val_one ((stdOrthonormalBasis ℂ V) i).val]
    change ‖(stdOrthonormalBasis ℂ V) i‖^2 = 1
    rw [(stdOrthonormalBasis ℂ V).norm_eq_one,one_pow]
  simp only [thirdMean,smul_apply,sum_apply,hu,sum_const,card_univ,Fintype.card_fin,hd]
  norm_num

def deviation (V : Submodule ℂ (Space L H)) (v : Space L H) : EndC L H →L[ℝ] ℝ :=
  expectation v - ‖v‖^2 • thirdMean V

theorem Kills.deviation (h : Kills V B) (v : Space L H) :
    Box.deviation V v B = Cooling.val B v := by
  rw [Box.deviation,sub_apply,smul_apply,h.mean,smul_zero,sub_zero]
  rfl

theorem Kills.total {ι : Type*} [Fintype ι] {Y : ι → EndC L H} (h : ∀ i, Kills V (Y i)) :
    Kills V (∑ i, Y i) := by
  intro v hv
  rw [sum_apply,sum_eq_zero fun i _ => h i v hv]

variable [NeZero L] [NeZero H]

def HoleTest (L H N : ℕ) [NeZero L] [NeZero H] (t : Twist) (d : ℕ) (Z : ℝ) :=
  ∀ n < N, ∀ v ∈ ground L H t n, ∀ l ≥ (1:ℝ), ∀ M ≥ (0:ℝ), ∀ Y : Cell L H → EndC L H,
    (∀ x, Supported (sites (inside x (l^2))) 0 (Y x) ∧ ‖Y x‖ ≤ M) →
    |deviation (ground L H t N) v (∑ x, Y x)| ≤ Z * (N-(n:ℝ)) * ‖v‖^2 * l^d * M

end FCI.Box
