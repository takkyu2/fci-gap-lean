module

public import FCI.MetricFloor

/-!
# The same unitary matches every particle sector of the two contact kernels
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Flow Filtering
variable [NeZero L] [NeZero H] (θ : Twist) (b : Window cutoff)

structure IsoZero (n : ℕ) (v : Space L H) : Prop where
  sector : Sector n v
  low : Low θ v
  pair : ∀ z, bx L H (isometryData θ) z v = 0

def connection (L H : ℕ) (θ : Twist) (b : Window cutoff) :=
  course b (hamiltonian L H θ) (velocity L H θ)

def change (L H : ℕ) (θ : Twist) (b : Window cutoff) :=
  ordered (connection L H θ b) 1

variable {θ} (h : Flat cutoff (hamiltonian L H θ) (velocity L H θ))
include h

omit [NeZero L] [NeZero H] in
theorem unit : change L H θ b ∈ _root_.unitary (EndC L H) := h.path_unit b 1

theorem charge_invariant (v : Space L H) (n : ℕ) :
    Sector n v ↔ Sector n (change L H θ b v) := by
  let U := change L H θ b
  have hu := unit b h
  have hc : Conserves U.toLinearMap :=
    (commute_charge U).mp (h.path_symmetry b (self_charge L H) (fun _ => h_charge θ) 1)
  refine ⟨fun hv => mem_sector.mp (hc.sector _ _ (mem_sector.mpr hv)),fun hv => ?_⟩
  rw [← mem_sector,sectorSpace,LinearMap.mem_ker]
  apply_fun U using (show Function.Injective U from
    (show Function.LeftInverse (star U : EndC L H) U from fun w =>
      DFunLike.congr_fun (show star U * U = 1 from hu.1) w).injective)
  change U.toLinearMap _ = U.toLinearMap _
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,← hc,
    map_smul,map_zero,sub_eq_zero]
  exact hv.charge_eq

theorem low_invariant (v : Space L H) :
    Low θ v ↔ Low θ (change L H θ b v) := by
  let U := change L H θ b
  let Q := boundedOp (high L H θ)
  have hc : Commute Q U := h.path_symmetry b (high_self θ) (fun _ => h_high θ) 1
  have he : Flow.pull U Q = Q := by
    rw [Flow.pull_apply,mul_assoc,hc.eq,← mul_assoc,
      show star U * U = 1 from (unit b h).1,one_mul]
  rw [low_iff,low_iff]
  change Cooling.val Q v = 0 ↔ Cooling.val Q (U v) = 0
  rw [← Flow.pull_val,he]

theorem carry (v : Space L H) (n : ℕ) :
    v ∈ ground L H θ n ↔ IsoZero θ n (change L H θ b v) := by
  have he := h.zero_cost b v
  rw [start,finish,contact_zero,contact_kernel] at he
  change ZeroMode θ n v ↔ _
  exact ⟨fun hv => ⟨(charge_invariant b h v n).mp hv.sector,
    (low_invariant b h v).mp hv.low,he.mp hv.pair⟩,
    fun hv => ⟨(charge_invariant b h v n).mpr hv.sector,
      (low_invariant b h v).mpr hv.low,he.mpr hv.pair⟩⟩

end MetricPath
end FCI.Box
