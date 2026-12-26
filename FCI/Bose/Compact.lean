module

public import FCI.Bose.Grid
public import FCI.Bose.Penalty

/-!
# Positive cost on the complement at fixed volume, for all real twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open Box

theorem penalty_cont (L H N : ℕ) : Continuous (Function.uncurry (penalty L H N)) := by
  apply Continuous.add _ ((deficit_cont _).comp continuous_snd)
  unfold energy
  simp only [hop_expect]
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((kin_smooth L H i j).continuous.comp continuous_fst).mul
    (((Bose.lower i).continuous_of_finiteDimensional.comp continuous_snd).inner
    ((Bose.lower j).continuous_of_finiteDimensional.comp continuous_snd))

variable {L H N : ℕ} [NeZero L] [NeZero H]

theorem penalty_gap (hm : L*H = 2*N) (hs : 3 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Twist, ∀ ψ ∈ (ground L H θ N)ᗮ,
      δ * ‖ψ‖^2 ≤ penalty L H N θ ψ := by
  have hsc (t : Twist) (a : ℂ) (ψ : State (Orb (Cell L H))) :
      penalty L H N t (a • ψ) = ‖a‖^2 * penalty L H N t ψ := by
    rw [penalty,penalty,energy_smul,deficit_smul,mul_add]
  obtain ⟨δ,hδ,h⟩ := common_gap square_compact (penalty_cont L H N)
    (fun t => penalty_nonneg N t) (W := fun t => ground L H t N)
    (fun _ _ => penalty_zero hm hs) (ground_two hm) hsc
  refine ⟨δ,hδ,fun θ ψ hψ => ?_⟩
  let f := fun t => (kin L H t, ground L H t N)
  have he {s t} (h : SameGrid L H s t) : f s = f t :=
    Prod.ext (kin_same h) (ground_same h N)
  obtain ⟨η,hη,eq⟩ := wrap (fun t => he (gridX L H t)) (fun t => he (gridY L H t)) θ
  have heq : ground L H θ N = ground L H η N := congrArg Prod.snd eq
  have hkin : kin L H θ = kin L H η := congrArg Prod.fst eq
  rw [heq] at hψ
  rw [penalty,hkin]
  exact h η hη ψ hψ


end FCI.Bose
