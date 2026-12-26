module

public import FCI.ThreeSpend

/-!
# Gram domination for the attenuated jets

The contraction part of the CAR is estimated in quadratic form order,
before comparing the torus jets with the diagonal factorial matrix.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol

variable {ι α E : Type*} [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def gramCost (a : ι → α → ℂ) (w : ι → E) :=
  ∑ i, ∑ j, ip (w i) ((∑ k, a i k * conj (a j k)) • w j)

theorem cost_norm (a : ι → α → ℂ) (w : ι → E) :
    gramCost a w = ∑ k, ‖∑ i, conj (a i k) • w i‖^2 := by
  simp only [gramCost,← ip_self,ip,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,
    Complex.re_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_assoc,mul_left_comm]

theorem gramCost_le (a : ι → α → ℂ) (d : α → ℝ) (hd : ∀ k, d k ^ 2 ≤ 1) (w : ι → E) :
    gramCost (fun i k => (d k:ℂ)*a i k) w ≤ gramCost a w := by
  rw [cost_norm,cost_norm]
  refine sum_le_sum fun k _ => ?_
  simp only [map_mul,Complex.conj_ofReal,mul_smul,← smul_sum,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (hd _)

def jetEntry (t : Deformation) (x : ℂ) (j : ℕ) {L H : ℕ} (k : Index L H) : ℂ :=
  (j.factorial:ℂ)⁻¹ * basisJet t x j k

variable {L H m : ℕ} (t : Deformation)

theorem uJet_line (x : ℂ) (j : ℕ) :
    uJet L H t x j = line t (fun k => (atten t k:ℂ) * jetEntry t x j k) := by
  simp only [uJet,dressed,line,jetEntry,smul_sum,← mul_smul]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm]

theorem jetEntry_inner (x : ℂ) (i j : ℕ) :
    ∑ k : Index L H, jetEntry t x i k * conj (jetEntry t x j k) =
      ((i.factorial:ℂ)*(j.factorial:ℂ))⁻¹ * overlapJet L H t x x i j := by
  simp only [jetEntry,map_mul,map_inv₀,map_natCast,overlapJet,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_inv_rev]; ring

def approxJet (i j : ℕ) : ℂ := if i=j then (i.factorial:ℂ)⁻¹ else 0

theorem scale_diag (i j : ℕ) :
    approxJet i j =
      ((i.factorial:ℂ)*j.factorial)⁻¹ * (if i=j then (i.factorial:ℂ) else 0) := by
  by_cases h : i=j
  · subst j
    simp only [approxJet,ite_true]
    field_simp [fac_ne]
  · simp [approxJet,h]

theorem jetEntry_error [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H) (x : ℂ) (i j : ℕ) :
    ‖(∑ k : Index L H, jetEntry t x i k * conj (jetEntry t x j k)) - approxJet i j‖ ≤
      windingError m i j := by
  have h := overlap_error hl hh t x x i j
  simp only [carrier_self,sub_self,JetSeries.coeff_zero,one_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,exp_zero,mul_one] at h
  push_cast at h
  rw [jetEntry_inner,scale_diag,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h
  rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))))

end FCI.Box
