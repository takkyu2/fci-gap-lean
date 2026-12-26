module

public import FCI.Bose.Pour.Translate

/-!
# Every patch can be filled at least to half density from a normalized ground state
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]
variable {N : ℕ}

theorem ground_unit (hm : L*H = 2*N) (t : Twist) :
    ∃ v ∈ Bose.ground L H t N, ‖v‖ = 1 := by
  have : Nontrivial (Bose.ground L H t N) :=
    Module.finrank_pos_iff.mp (by rw [ground_two hm]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : Bose.ground L H t N)
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  refine ⟨(‖x.val‖⁻¹:ℂ) • x.val,(Bose.ground L H t N).smul_mem _ x.property,?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (norm_pos_iff.mpr hn),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

omit [NeZero L] [NeZero H] in
theorem ground_count {t : Twist} {v : Space L H} (hv : v ∈ Bose.ground L H t N)
    (hn : ‖v‖ = 1) : countIn univ v = (N:ℝ) := by
  have he := (show Dark t N v from hv).sector.charge_eq
  rw [count_energy,energy,he,inner_smul_right,nat_re,hn,one_pow,mul_one]

theorem average_supply (t : Twist) (S : Finset (Cell L H)) {v : Space L H}
    :
    (∑ u, countIn (sites S) (move t u v)) = S.card * countIn univ v := by
  have hc (x : Cell L H) :
      ∑ u, ∑ i : Fin 2, ‖ann (x,i) (move t u v)‖^2 = countIn univ v := by
    conv_rhs => rw [countIn,Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u => ?_
    exact sum_congr rfl fun i _ => by
      rw [← Pour.lower_sq,move,shuffle_lower,norm_smul,border_norm,
        shuffle_norm _ (border_norm t u),one_mul,Pour.lower_sq]
      rfl
  simp only [countIn,sites,sum_product]
  rw [sum_comm]
  simp_rw [hc]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem supply (hm : L*H = 2*N) (hs : 3 ≤ N) (t : Twist) (S : Finset (Cell L H)) :
    ∃ v ∈ Bose.ground L H t N, ‖v‖ = 1 ∧ S.card / (2:ℝ) ≤ countIn (sites S) v := by
  obtain ⟨v,hv,hn⟩ := ground_unit hm t
  have he := average_supply (v := v) t S
  rw [ground_count hv hn] at he
  by_contra h
  have hlt (u : Cell L H) : countIn (sites S) (move t u v) < S.card / (2:ℝ) :=
    not_le.mp fun hx => h ⟨_,moved hs u hv,(shuffle_norm _ (border_norm t u) v).trans hn,hx⟩
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun u _ => hlt u)
  rw [he,sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Cell L H) = 2*N by
    simpa [Cell] using hm] at hh
  push_cast at hh
  linarith

omit [NeZero L] [NeZero H] in
theorem ground_field {t : Twist} {v : Space L H}
    (hv : v ∈ Bose.ground L H t N) (x : Cell L H) (z : ℂ) :
    field t v x z = 0 := by
  have hh : Dark t N v := hv
  have he := intensity t v x z
  have hz : Canonical.spinHit L H t (z+pos (loc x)) v = 0 :=
    Canonical.spinHit_zero.mpr (hh.pair _)
  rw [Canonical.mass,Canonical.spinHit_eq,hz,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    reading,← mul_assoc] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he.symm).resolve_left (mul_pos ratio_pos (exp_pos _)).ne'))

end FCI.Bose.Pour
