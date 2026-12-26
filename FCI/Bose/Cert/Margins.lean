module

public import FCI.Bose.Cert.Three
public import FCI.MarginScale

/-!
# Three-body exchange of symmetric particles, including the constant coefficient
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

open Real Filter Topology

theorem bounds {r : Row} (hr : r ∈ rows) :
    r.t ≤ 5 ∧ r.blocks.Pairwise (fun a b => a.i < b.i) ∧
    ∀ b ∈ r.blocks, b.i ≤ 6 ∧ (b.entries.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a ∈ b.entries, a.1 ≤ 5 ∧ a.1 ≤ r.t+b.i ∧ r.t+b.i-a.1 ≤ 6 := by
  have hv := valid
  rw [legal,Bool.and_eq_true,List.all_eq_true] at hv
  have hh := hv.2 r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  exact ⟨hh.1.1,List.pairwise_map.mp hh.1.2,fun b hb =>
    ⟨(hh.2 b hb).1.1,(hh.2 b hb).1.2,fun a ha =>
      ⟨((hh.2 b hb).2 a ha).1.1,((hh.2 b hb).2 a ha).1.2,((hh.2 b hb).2 a ha).2⟩⟩⟩

theorem good {r : Row} (hr : r ∈ rows) : Good r :=
  ⟨(bounds hr).1.trans (by decide),(bounds hr).2.1,
    fun b hb => ((bounds hr).2.2 b hb).1.trans (by decide),
    fun b hb a ha => (((bounds hr).2.2 b hb).2.2 a ha).2.1⟩

theorem ellPrice_bound : acc rows ellPrice < 601/1000 := by
  have he : acc rows ellPrice = (etaNum rows:ℝ) / (den:ℝ)^2 := by
    rw [etaNum,acc_cast,div_eq_mul_inv,acc_right]
    refine acc_congr fun r _ => ?_
    rw [ellPrice,div_eq_mul_inv,sq (r.ell:ℝ),Int.cast_mul]
  have hp : (1000:ℝ)*etaNum rows < 601 * (den:ℝ)^2 := by exact_mod_cast price
  rw [he,div_lt_div_iff₀ (pow_pos den_pos _) (by norm_num)]
  rwa [mul_comm]


def signedCoeff (z : ℕ) := 3 * ((-1:ℝ)/2)^z

def threePrice (z : ℕ) (ε : ℝ) :=
  acc rows (fun r => rowPrice r z ε)

def target (z : ℕ) : ℤ :=
  (if z%2 = 0 then (3:ℤ) else -3) * (threeDen / 2^z)

theorem target_eq {z : ℕ} (hu : z ≤ 17) :
    (target z:ℝ) = (threeDen:ℝ) * signedCoeff z := by
  have hd : 2^z ∣ threeDen := (pow_dvd_pow (2:ℕ) (show z ≤ 18 by omega)).trans (by decide)
  have hi : (2:ℤ)^z ∣ (threeDen:ℤ) := by exact_mod_cast hd
  rw [target,Int.cast_mul,Int.cast_div_charZero hi,Int.cast_natCast,
    Int.cast_pow,signedCoeff,div_pow,neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  push_cast
  split <;> ring

theorem margin_eq {z : ℕ} (hu : z ≤ 17) :
    (margin rows z:ℝ) = (threeDen:ℝ) * (signedCoeff z - threePrice z 0) := by
  change ((target z - total (fun r : Row => total (fun b => triInteger r b z)
    r.blocks) rows : ℤ):ℝ) = _
  rw [Int.cast_sub,acc_cast,target_eq hu,threePrice,mul_sub,acc_left]
  congr 1
  refine acc_congr fun r hr => ?_
  rw [acc_cast,rowPrice,acc_left]
  exact acc_congr fun _ hb => triInteger_eq (good hr) hb z

def active (z : ℕ) := z ≤ 11 ∧ z ≠ 1

theorem margin_pos {z : ℕ} (hz : active z) : threePrice z 0 < signedCoeff z := by
  obtain ⟨hu,h1⟩ := hz
  have hm := three_margins z (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega)
  have hp : (0:ℤ) < threeDen := by decide
  have he : (0:ℝ) < (margin rows z:ℝ) := by
    have h : (0:ℤ) < margin rows z := by omega
    exact_mod_cast h
  rw [margin_eq (by omega : z ≤ 17)] at he
  exact sub_pos.mp (pos_of_mul_pos_right he threeDen_pos.le)

theorem threePrice_cont (z : ℕ) : Continuous (threePrice z) := by
  unfold threePrice
  refine acc_cont (f := fun r => rowPrice r z) fun r _ => ?_
  unfold rowPrice
  refine acc_cont (f := fun b => blockPrice r b z) fun b _ => ?_
  unfold blockPrice
  by_cases h : z ≤ r.t+b.i <;> simp only [h,ite_true,ite_false] <;> fun_prop

def Fits (ε : ℝ) := ∀ z, active z → threePrice z ε ≤ signedCoeff z

theorem slack : ∃ ε : ℝ, 0 < ε ∧ Fits ε := by
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ range 12, active z → threePrice z ε ≤ signedCoeff z := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : active z
    · filter_upwards [(threePrice_cont z).continuousAt.eventually
        (gt_mem_nhds (margin_pos hz))] with ε he
      exact fun _ => (show threePrice z ε < signedCoeff z from he).le
    · exact Eventually.of_forall fun _ h => False.elim (hz h)
  obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and
    (ht.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  exact ⟨ε,hε,fun z hz => he z (mem_range.mpr (Nat.lt_succ_of_le hz.1)) hz⟩


end FCI.EvenCert
