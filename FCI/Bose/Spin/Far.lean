module

public import FCI.Bose.Spin.Factor

/-!
# Row commutators with probes outside a spin disk
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

def bracket (j : Orb (Cell L H)) (A : EndC L H) (u : Space L H) :=
  Bose.lower j (A u) - A (Bose.lower j u)

omit [NeZero L] [NeZero H] in
theorem bracket_bound (j : Orb (Cell L H)) (ha : ‖A‖ ≤ ε) (hu : ‖u‖ ≤ 1) :
    ‖bracket j A u‖ ≤ 2*ε := by
  refine (norm_sub_le ..).trans ?_
  rw [two_mul]
  apply add_le_add
  · exact (lower_contract _ _).trans ((A.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ha))
  exact (A.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((lower_contract j _).trans hu)).trans ha)

omit [NeZero L] [NeZero H] in
theorem bracket_remote {S : Finset (Orb (Cell L H))} (hj : j ∉ S)
    (hb : Supported S 0 B) (he : ‖A-B‖ ≤ ε) (hu : ‖u‖ ≤ 1) :
    ‖bracket j A u‖ ≤ 2*ε := by
  have hh : Bose.lower j (B u) = B (Bose.lower j u) :=
    Body.disjoint (Body.lower (mem_singleton_self j)) hb (disjoint_singleton_left.mpr hj) _
  have h := bracket_bound j he hu
  rwa [bracket,sub_apply,map_sub,sub_apply,hh,
    sub_sub_sub_cancel_right] at h

namespace Bounds
variable (p : Bounds)

theorem far_kin (h : Low (plane L H t) u) (hu : ‖u‖ ≤ 1) (ha : ‖A‖ ≤ 1)
    (hb : Supported (sites (inside x R)) 0 B) (he : ‖A-B‖ ≤ ε)
    (hi : R+m < sep x i.1) (hm : exp (-p.r*m) ≤ ε) :
    ‖Bose.row (kin L H t i) (A u)‖ ≤ orbitals L H*(p.C*(2*ε)) := by
  have hid : Bose.row (kin L H t i) (A u) = ∑ j, kin L H t i j • bracket j A u := by
    have hz := congrArg (fun z => A z) (kin_kills h i)
    simp only [row_apply,map_sum,map_smul,map_zero] at hz
    simp only [row_apply,bracket,smul_sub,sum_sub_distrib,hz,sub_zero]
  rw [hid]
  have hp := p.nn
  have hh := (exp_pos _).le.trans hm
  have one (j : Orb (Cell L H)) :
      ‖kin L H t i j • bracket j A u‖ ≤ p.C*(2*ε) := by
    rw [norm_smul]
    by_cases hj : j ∈ sites (inside x R)
    · have hx : sep x j.1 ≤ R := (mem_filter.mp (mem_product.mp hj).1).2
      have hv : m ≤ sep i.1 j.1 := by linarith only [hi,hx,sep_tri x j.1 i.1,sep_symm i.1 j.1]
      refine (mul_le_mul (p.far hv t) (bracket_bound j ha hu) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc,mul_one,mul_comm (exp _)]
      gcongr
    exact mul_le_mul (p.kin_le t i j) (bracket_remote hj hb he hu) (norm_nonneg _) hp
  exact (norm_sum_le ..).trans ((sum_le_sum (fun j _ => one j)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,orbitals]))

end Bounds

end FCI.Bose.Spin
