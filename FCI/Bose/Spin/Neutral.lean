module

public import FCI.Bose.Spin.Words

/-!
# Pinching a local spin observable in total charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Fock Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B : BOp ι}

theorem Supported.norm_slices (hb : Supported S 0 B) (v : State ι) :
    ‖B v‖^2 = ∑ n ∈ range (Fintype.card ι+1), ‖B (slice n v)‖^2 := by
  have he : Supported S 0 (star B*B) := by simpa using hb.adj.mul hb
  have h : Cooling.val (star B*B) v =
      ∑ n ∈ range (Fintype.card ι+1), Cooling.val (star B*B) (slice n v) :=
    he.conserves.energy_sum v
  simpa only [square_val] using h

theorem neutral_contract (h : SameSectors A B) (hb : Supported S 0 B) : ‖B‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he : ‖v‖^2 = ∑ n ∈ range (Fintype.card ι+1), ‖slice n v‖^2 :=
    (Supported.one S).norm_slices v
  apply le_of_sq_le_sq _ (by positivity)
  rw [hb.norm_slices,mul_pow,he,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Box.Mesh.self_test (by positivity)
  have hn : Sector n (B (slice n v)) := hb.conserves.at_slice _ n
  rw [← h n _ _ hn (slice_sector n v)]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (A.le_opNorm _) (norm_nonneg _))

theorem symmetric_part (ha : A ∈ spinSpace S) :
    ∃ B, Supported S 0 B ∧ star B = B ∧ ‖B‖ ≤ 2*‖A‖ ∧
      ∀ n, ∀ v : State ι, Sector n v → Cooling.val B v = 2*Cooling.val A v := by
  obtain ⟨D,hd,he⟩ := neutral_part ha
  have hw : Supported S 0 (star D) := by simpa using hd.adj
  refine ⟨D+star D,hd.add hw,by rw [star_add,star_star,add_comm],?_,?_⟩
  · have ht := norm_add_le D (star D)
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map] at ht
    exact ht.trans ((add_le_add (neutral_contract he hd) (neutral_contract he hd)).trans_eq (two_mul _).symm)
  · intro n v hv
    rw [val_add,Cooling.val,Cooling.val,Cooling.val,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (D v) v,Complex.conj_re,
      he n v v hv hv,two_mul]


end FCI.Bose.Spin
