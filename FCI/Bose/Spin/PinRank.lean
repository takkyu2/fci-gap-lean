module

public import FCI.Bose.Spin.Pins

/-!
# Polynomial dimension cost per missing spin boson
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box _root_.FCI.Frame Fock
variable {L H n : ℕ} {θ : Twist} {α : Type} {t : α → ℂ} {b : α → ℕ}

theorem pin_single (L H : ℕ) (θ : Twist) (t : α → ℂ) (b : α → ℕ) :
    finrank ℂ (pinSpace L H θ 1 t b) ≤ 2*(L*H) := by
  let F : pinSpace L H θ 1 t b →ₗ[ℂ] (Orb (Cell L H) → ℂ) :=
    LinearMap.pi fun i => (observe {i}).toLinearMap.domRestrict _
  have hf : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply Subtype.ext
    apply PiLp.ext
    intro s
    change u.val s = 0
    by_contra he
    obtain ⟨i,rfl⟩ := card_eq_one.mp (u.prop.1.sector s he)
    exact he (congrFun hu i)
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans_eq ?_
  simp [Orb,Cell,mul_comm]

theorem powers (n d : ℕ) : n^(d+1) + (n+1)^d ≤ (n+1)^(d+1) := by
  rw [pow_succ,pow_succ,mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) _

variable [NeZero L] [NeZero H] [Fintype α]

theorem pin_count (θ : Twist) (n d : ℕ) (ht : Distinct (2*L) H t)
    (hb : ∀ i, 0 < b i ∧ b i ≤ 2) (hs : 2*(n+1)+d+∑ i, b i = L*H) :
    finrank ℂ (pinSpace L H θ (n+1) t b) ≤ (n+1)^d * (2*(L*H)) := by
  induction n generalizing α d with
  | zero => simpa using pin_single L H θ t b
  | succ n ih =>
    induction d generalizing α with
    | zero =>
      obtain ⟨z,hz⟩ := (fresh_dense (2*L) H t).nonempty
      have ht' := ht.extend hz
      have hi := ih 0 ht' (extend_bound hb (k:=2) (by decide)) (by rw [extend_sum]; omega)
      have hk := pin_over (n:=n+2) θ (by omega) ht'
        (extend_bound hb (k:=1) (by decide)) (by rw [extend_sum]; omega)
      refine (pin_split L H θ (n+1) t b z).trans ?_
      simpa only [hk,add_zero,pow_zero] using! (Nat.add_le_add hi hk.le)
    | succ d ihd =>
      obtain ⟨z,hz⟩ := (fresh_dense (2*L) H t).nonempty
      have ht' := ht.extend hz
      have hi := ih (d+1) ht' (extend_bound hb (k:=2) (by decide)) (by rw [extend_sum]; omega)
      have hk := ihd ht' (extend_bound hb (k:=1) (by decide)) (by rw [extend_sum]; omega)
      refine (pin_split L H θ (n+1) t b z).trans ((Nat.add_le_add hi hk).trans ?_)
      rw [←add_mul]
      exact Nat.mul_le_mul_right _ (powers (n+1) d)

end FCI.Bose.Spin
