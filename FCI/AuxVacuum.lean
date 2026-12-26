module

public import FCI.PostCharge

/-!
# A charged eigenvector at zero unpenalized energy

The particle number is deduced coefficient by coefficient from the
eigenvalue equation. Maximal filling then excludes a negative level.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {v : Space L H}

theorem aux_zero (hz : aux t v = 0) :
    Low t v ∧ ∀ z, Jets.pair (row t) v z = 0 := by
  have hu := upper_nn t v
  have hc := contact_nonneg t v
  rw [aux] at hz
  have he : excessCost t v = 0 := by linarith
  exact ⟨low_iff.mpr he,contact_zero.mp (by linarith)⟩

theorem hit_zero (hz : aux t v = 0) (x : Cell L H) (i : Kind) (z : ℂ) :
    hit t x i z v = 0 := by
  obtain ⟨hl,hp⟩ := aux_zero hz
  cases i with
  | some j => exact hl (x,j)
  | none =>
    have he := reading_contact t v x z
    rw [reading,density,hp,norm_zero,zero_pow (by decide),mul_zero] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (exp_pos _).ne'))

theorem aux_kills (hz : aux t v = 0) : auxOp L H t v = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  generalize hw : auxOp L H t v = w
  conv_lhs => rhs; rw [← hw]
  simp only [auxOp,localOp,LinearMap.sum_apply,inner_sum,piece_inner,hit_zero hz,
    inner_zero_right,mul_zero,integral_zero,sum_const_zero]

variable {s a : ℝ}

omit [NeZero L] [NeZero H] in
theorem debt_coefficient (he : (s:ℂ) • debt L H N v = (a:ℂ) • v)
    (x : Finset (Orb (Cell L H))) (hx : v x ≠ 0) :
    s * (N - (x.card:ℝ)) = a := by
  have hh := congrArg (fun y : Space L H => y x) he
  simp only [debt,PiLp.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,PiLp.sub_apply,charge_at,smul_eq_mul,← sub_mul,← mul_assoc] at hh
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact mul_right_cancel₀ hx hh

theorem aux_vacuum (hm : L*H = 3*N) (hl : 36 < L*H)
    (hs : 0 < s) (he : shiftedAux L H N s t v = (a:ℂ) • v) (hv : v ≠ 0)
    (hz : aux t v = 0) : (a = 0 ∧ v ∈ ground L H t N) ∨ s ≤ a := by
  rw [shiftedAux,LinearMap.add_apply,aux_kills hz,zero_add,LinearMap.smul_apply] at he
  obtain ⟨x,hx⟩ := some_component hv
  have h := debt_coefficient he x hx
  have hn : Sector x.card v := by
    intro y hy
    have hh := mul_left_cancel₀ hs.ne' ((debt_coefficient he y hy).trans h.symm)
    exact_mod_cast (sub_right_injective hh)
  have hw : ZeroMode t x.card v := ⟨hn,(aux_zero hz).1,(aux_zero hz).2⟩
  have hb : x.card ≤ N := by
    by_contra! hn'
    have := max_filling hw (by omega) hv
    omega
  rcases lt_or_eq_of_le hb with hh|hh
  · right
    rw [← h]
    have h' : (x.card:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hh
    exact le_mul_of_one_le_right hs.le (by linarith)
  · left
    rw [hh] at h hw
    exact ⟨by linarith,hw⟩

end FCI.Box
