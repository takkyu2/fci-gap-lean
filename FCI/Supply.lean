module

public import FCI.TorusShift

/-!
# Filling an arbitrary patch at mean density at least one third

Only a nonempty physical ground space and the twist-covariant translations
are used. No estimate on the differences of ground-state marginals is needed.
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock

variable {L H N : ℕ} [NeZero L] [NeZero H]

def sites (S : Finset (Cell L H)) : Finset (Orb (Cell L H)) :=
  S ×ˢ (univ : Finset (Fin 2))

theorem ground_unit (hm : L*H = 3*N) (t : Twist) :
    ∃ v ∈ ground L H t N, ‖v‖ = 1 := by
  have : Nontrivial (ground L H t N) :=
    Module.finrank_pos_iff.mp (by rw [ground_three hm]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : ground L H t N)
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  refine ⟨(‖x.val‖⁻¹:ℂ) • x.val,(ground L H t N).smul_mem _ x.property,?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (norm_pos_iff.mpr hn),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

omit [NeZero L] [NeZero H] in
theorem ground_count {t : Twist} {v : Space L H} (hv : v ∈ ground L H t N)
    (hn : ‖v‖ = 1) : countIn univ v = (N:ℝ) := by
  have he := (show ZeroMode t N v from hv).sector.charge_eq
  rw [count_energy,energy,he,inner_smul_right,nat_re,hn,one_pow,mul_one]

theorem average_supply {t : Twist} (S : Finset (Cell L H)) {v : Space L H}
    {T : Cell L H → Op (Orb (Cell L H))}
    (ht : ∀ u, Implements (T u) (shiftCell u) (border t u)) :
    (∑ u, countIn (sites S) (T u v)) = S.card * countIn univ v := by
  have hc (x : Cell L H) :
      ∑ u, ∑ i : Fin 2, ‖ann (x,i) (T u v)‖^2 = countIn univ v := by
    conv_rhs => rw [countIn,Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u => ?_
    exact sum_congr rfl fun i _ => by
      rw [(ht u).step,norm_smul,(ht u).phase,(ht u).norm,one_mul]
      rfl
  simp only [countIn,sites,sum_product]
  rw [sum_comm]
  simp_rw [hc]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem supply (hm : L*H = 3*N) (hs : 36 < L*H) (t : Twist) (S : Finset (Cell L H)) :
    ∃ v ∈ ground L H t N, ‖v‖ = 1 ∧ S.card / (3:ℝ) ≤ countIn (sites S) v := by
  obtain ⟨v,hv,hn⟩ := ground_unit hm t
  choose T ht using fun u : Cell L H => monomial (shiftCell u) (border_norm t u)
  have he := average_supply (v := v) S ht
  rw [ground_count hv hn] at he
  by_contra h
  have hlt (u : Cell L H) : countIn (sites S) (T u v) < S.card / (3:ℝ) :=
    not_le.mp fun hx => h ⟨_,translated_ground hm hs (ht u) hv,((ht u).norm v).trans hn,hx⟩
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun u _ => hlt u)
  rw [he,sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Cell L H) = 3*N by
    simpa [Cell] using hm] at hh
  push_cast at hh
  linarith

theorem supply_charge (hm : L*H = 3*N) (hs : 36 < L*H) (t : Twist)
    (S : Finset (Cell L H)) {fs : List (Orb (Cell L H) → ℂ)} {c τ : ℝ}
    (hc : CompleteTest (word fs) c τ) (ht : 0 ≤ τ) :
    ∃ g ∈ ground L H t N, ‖g‖ = 1 ∧ ∀ v,
    ∑ i, signed N (changePatch (word fs) c τ (sites S) g v i) ≤ signed N v -
      τ * ((S.card / (3:ℝ) - fs.length) * ‖word fs v‖^2 - countIn (sites S) (word fs v)) := by
  obtain ⟨g,hg,hn,he⟩ := supply hm hs t S
  refine ⟨g,hg,hn,fun v => ?_⟩
  unfold signed
  rw [hc.patch_deficit ht _ hn]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right he _) (sq_nonneg _)) _) ht) _

end FCI.Box
