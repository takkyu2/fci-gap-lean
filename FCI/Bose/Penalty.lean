module

public import FCI.Bose.Doublet
public import FCI.Bose.Current
public import FCI.Chemical

/-!
# Control of the charge sectors of the physical hard-core hopping
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ → Prop) [DecidablePred p]

theorem mask_term (ψ : State ι) (i j : ι) :
    mask p (raise i (lower j ψ)) = raise i (lower j (mask p ψ)) := by
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s.erase i
    · simp [mask_at,raise_at,lower_at,hi,hj]
    have hc : (insert j (s.erase i)).card = s.card := by
      rw [card_insert_of_notMem hj,card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    by_cases hp : p s.card <;> simp [mask_at,raise_at,lower_at,hi,hj,hc,hp]
  · simp [mask_at,raise_at,hi]

theorem mask_hop (ψ : State ι) (h : Matrix ι ι ℂ) : mask p (hop h ψ) = hop h (mask p ψ) := by
  simp only [hop,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,map_smul,
    mask_term]


open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable [NeZero L] [NeZero H] {N n : ℕ} {θ : Twist} {ψ : Space L H}

theorem kinetic_nn (θ : Twist) (ψ : Space L H) : 0 ≤ energy (hop (kin L H θ)) ψ := by
  refine le_trans ?_ (upper_cost θ ψ)
  rw [projector_count (plane_proj θ).compl]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

theorem kinetic_zero (θ : Twist) (ψ : Space L H) :
    energy (hop (kin L H θ)) ψ = 0 ↔ hop (kin L H θ) ψ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [energy,h,inner_zero_right,Complex.zero_re]⟩
  apply (kernel θ ψ).mpr
  apply (empty_upper (plane_proj θ)).mp
  have he : 0 ≤ energy (hop (1-plane L H θ)) ψ := by
    rw [projector_count (plane_proj θ).compl]
    exact sum_nonneg fun _ _ => sq_nonneg _
  linarith [upper_cost θ ψ]

def penalty (L H N : ℕ) (θ : Twist) (ψ : Space L H) :=
  energy (hop (kin L H θ)) ψ + deficit N ψ

theorem penalty_nonneg (N : ℕ) (θ : Twist) (ψ : Space L H) :
    0 ≤ penalty L H N θ ψ := add_nonneg (kinetic_nn θ ψ) (deficit_nonneg N ψ)

theorem sector_of_dense (hm : L*H = 2*N) (hs : 3 ≤ N)
    (hd : AtLeast N ψ) (hb : hop (kin L H θ) ψ = 0) : Sector N ψ := by
  intro s h
  have hn := hd s h
  by_contra he
  have hne : Fock.slice s.card ψ ≠ 0 := by
    intro he
    exact h (by simpa [slice_at] using congrArg (observe s) he)
  have hp := overfilled hm (by omega) (show N < s.card by omega) (slice_sector _ _) hne θ
  apply hp.ne'
  apply (kinetic_zero θ _).mpr
  change hop (kin L H θ) (mask (· = s.card) ψ) = 0
  rw [← mask_hop,hb,map_zero]

theorem penalty_zero (hm : L*H = 2*N) (hs : 3 ≤ N) :
    penalty L H N θ ψ = 0 ↔ ψ ∈ ground L H θ N := by
  rw [← canonical_eq hs θ 0,canonicalKernel,Submodule.mem_inf,
    LinearMap.mem_ker,LinearMap.mem_ker,charge_iff]
  simp only [hard,spinHamiltonian,Complex.ofReal_zero,zero_smul,sub_zero]
  rw [penalty,add_eq_zero_iff_of_nonneg (kinetic_nn θ _) (deficit_nonneg _ _),deficit_zero,
    kinetic_zero]
  exact ⟨fun h => ⟨sector_of_dense hm hs h.2 h.1,h.1⟩,fun h => ⟨h.2,h.1.atLeast⟩⟩

end FCI.Bose
