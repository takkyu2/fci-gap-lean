module

public import FCI.Bose.Pour.Census
public import FCI.PatchCharge

/-!
# A two-copy hard-core patch exchange without fermionic parity factors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {i : ι} {B : Finset ι}

def crossPatch (B : Finset ι) (t : Finset ι) :
    State ι →ₗ[ℂ] State ι →ₗ[ℂ] State ι :=
  LinearMap.mk₂ ℂ (fun v g : State ι => (WithLp.toLp 2 fun s =>
    v (recombine B s t) * g (recombine B t s) : State ι))
    (by intros; apply PiLp.ext; intro s; simp [add_mul])
    (by intros; apply PiLp.ext; intro s; simp; ring)
    (by intros; apply PiLp.ext; intro s; simp [mul_add])
    (by intros; apply PiLp.ext; intro s; simp; ring)

theorem crossPatch_at (B : Finset ι) (t : Finset ι) (v g : State ι) (s : Finset ι) :
    crossPatch B t v g s =
     v (recombine B s t) * g (recombine B t s) := rfl

theorem crossPatch_norm (B : Finset ι) (v g : State ι) :
    ∑ t, ‖crossPatch B t v g‖^2 = ‖v‖^2 * ‖g‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,crossPatch_at,norm_mul,mul_pow]
  rw [sum_comm]
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun s t : Finset ι =>
    ‖v (recombine B s t)‖^2 * ‖g (recombine B t s)‖^2),
    ← Fintype.sum_prod_type' (f := fun s t => ‖v s‖^2 * ‖g t‖^2)]
  exact Fintype.sum_equiv (interchange B) _ _ fun _ => rfl

theorem crossPatch_out (hi : i ∉ B) (t : Finset ι) (v g : State ι) :
    Bose.lower i (crossPatch B t v g) = crossPatch B t (Bose.lower i v) g := by
  apply PiLp.ext
  intro s
  have hm : i ∈ recombine B s t ↔ i ∈ s := by simp [recombine,hi]
  by_cases hs : i ∈ s
  · simp [lower_at,crossPatch_at,hm,hs]
  have h₁ : recombine B (insert i s) t = insert i (recombine B s t) := by
    ext; simp [recombine]; grind
  have h₂ : recombine B t (insert i s) = recombine B t s := by ext; simp [recombine]; grind
  simp [crossPatch_at,lower_at,hs,hm,h₁,h₂]

theorem crossPatch_in (hi : i ∈ B) (t : Finset ι) (v g : State ι) :
    Bose.lower i (crossPatch B t v g) = crossPatch B t v (Bose.lower i g) := by
  apply PiLp.ext
  intro s
  have hm : i ∈ recombine B t s ↔ i ∈ s := by simp [recombine,hi]
  by_cases hs : i ∈ s
  · simp [lower_at,crossPatch_at,hm,hs]
  have h₁ : recombine B (insert i s) t = recombine B s t := by ext; simp [recombine]; grind
  have h₂ : recombine B t (insert i s) = insert i (recombine B t s) := by
    ext; simp [recombine]; grind
  simp [crossPatch_at,lower_at,hs,hm,h₁,h₂]

theorem crossPatch_count (B : Finset ι) (v g : State ι) :
    ∑ t, countIn univ (crossPatch B t v g) =
      ‖v‖^2 * countIn B g + countIn Bᶜ v * ‖g‖^2 := by
  simp_rw [← partition_count B (crossPatch B _ _ _)]
  rw [sum_add_distrib]
  congr 1
  · simp only [countIn,← Pour.lower_sq]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [crossPatch_in hi,crossPatch_norm]
  · simp only [countIn,← Pour.lower_sq]
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [crossPatch_out (mem_compl.mp hi),crossPatch_norm]

end FCI.Bose.Pour
