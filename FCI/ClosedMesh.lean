module

public import FCI.FacePhase

/-!
# Multiplying the face relations on the closed grid
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh
variable {I : Type*} {a b : I → ℂ} {ε : ℝ}

theorem compare_products (s : Finset I) (ha : ∀ i, ‖a i‖ = 1)
    (hb : ∀ i, ‖b i‖ = 1) (he : ∀ i, ‖a i-b i‖ ≤ ε) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ s.card*ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i * ∏ j ∈ s, a j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_prod,hb]
    simp only [ha,prod_const_one,one_mul,mul_one]
    linarith only [ih,he i]

variable [Fintype I] {ω : ℂ}

theorem obstruction (X Y : Equiv.Perm I) (hw : ‖ω‖ = 1) (hw' : ω ^ Fintype.card I = cubeRoot)
    (ha : ∀ i, 1/4 ≤ ‖a i‖) (hb : ∀ i, 1/4 ≤ ‖b i‖)
    (he : ∀ i, ‖a (Y i)*b i - ω*(b (X i)*a i)‖ ≤ ε) :
    1 ≤ Fintype.card I * (32*ε) := by
  let A i := phase (a (Y i)*b i)
  let B i := phase (ω*(b (X i)*a i))
  have h₁ (i) : 1/16 ≤ ‖a (Y i)*b i‖ := by
    rw [norm_mul]
    exact le_trans (by norm_num) (mul_le_mul (ha _) (hb _) (by norm_num) (norm_nonneg _))
  have h₂ (i) : 0 < ‖ω*(b (X i)*a i)‖ := by
    rw [norm_mul,hw,one_mul,norm_mul]
    exact mul_pos (lt_of_lt_of_le (by norm_num) (hb _)) (lt_of_lt_of_le (by norm_num) (ha _))
  have h₃ (i) : ‖A i‖ = 1 := phase_norm (lt_of_lt_of_le (by norm_num) (h₁ i))
  have h₄ (i) : ‖B i‖ = 1 := phase_norm (h₂ i)
  have h := compare_products univ h₃ h₄ (fun i => (phase_error (h₁ i) (h₂ i)).trans
    (mul_le_mul_of_nonneg_left (he _) (by norm_num)))
  have hi : phase ω = ω := by rw [phase,hw,Complex.ofReal_one,div_one]
  have hh : (∏ i, B i) = cubeRoot * ∏ i, A i := by
    simp only [A,B,phase_mul,hi,prod_mul_distrib,prod_const,card_univ,hw']
    rw [Equiv.prod_comp X (fun i => phase (b i)),Equiv.prod_comp Y (fun i => phase (a i))]
    ring
  rw [hh,← one_sub_mul,norm_mul,norm_prod,card_univ] at h
  simp only [h₃,prod_const_one,mul_one] at h
  exact cube_separated.trans h

end FCI.Box.Mesh
