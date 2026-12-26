module

public import FCI.Bose.Loss.Binomial
public import FCI.Bose.Loss.Degree

/-!
# Finite-capacity loss amplitudes and their intertwining identity
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

def amp (a : ℝ) (l n : Digit K) : ℂ := (√(prob a (n+l).val l.val):ℂ)

theorem legal {n l : Digit K} (h : amp a l n ≠ 0) : n.val + l.val ≤ K := by
  by_contra hh
  have he : (n+l).val < l.val := by rw [Fin.val_add_eq_ite]; split <;> omega
  simp [amp,prob_zero _ he] at h

theorem amp_grade (a : ℝ) (l : Digit K) : Grade l.val l (amp a l) := by
  intro n hn
  have h := legal hn
  rw [Fin.val_add_eq_ite,ite_eq_right (by omega)]
  push_cast
  rfl

theorem amp_sq (ha : a ∈ Set.Icc (0:ℝ) 1) (l n : Digit K) :
    ‖amp a l n‖^2 = prob a (n+l).val l.val := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (prob_nn ha _ _)]

def radical (n : Digit K) : ℂ := (√(n.val:ℝ):ℂ)

theorem rad_top (s : Digit K) (hs : s.val = K) : radical (s+1) = 0 := by
  have he : s = Fin.last K := Fin.ext hs
  simp [radical,he]

theorem amp_next (ha : a ∈ Set.Icc (0:ℝ) 1) (l n : Digit K) :
    radical (n+1)*amp a l (n+1) = (a:ℂ)*amp a l n*radical (n+l+1) := by
  by_cases h : n.val + l.val < K
  · have he : (n+l).val = n.val+l.val := by rw [Fin.val_add_eq_ite,ite_eq_right (by omega)]
    have hi : n+l ≠ Fin.last K := fun hh => by rw [hh,Fin.val_last] at he; omega
    have hj : n ≠ Fin.last K := fun hh => by rw [hh,Fin.val_last] at h; omega
    have hd := amp_recur ha (Nat.le_add_left l.val n.val)
    rw [Nat.add_sub_cancel] at hd
    simp only [amp,radical,add_right_comm n 1 l,Fin.val_add_one,hi,hj,ite_false,he,
      Nat.cast_add,Nat.cast_one]
    exact_mod_cast hd
  have hu : radical (n+1)*amp a l (n+1) = 0 := by
    by_cases he : n.val = K
    · rw [rad_top n he,zero_mul]
    by_cases hh : amp a l (n+1) = 0
    · rw [hh,mul_zero]
    have ht := legal hh
    rw [Fin.val_add_one,ite_eq_right (show n ≠ Fin.last K from fun hh => he (congrArg Fin.val hh))] at ht
    omega
  rw [hu]
  by_cases he : amp a l n = 0
  · rw [he,mul_zero,zero_mul]
  have ht := legal he
  have hk : (n+l).val = K := by rw [Fin.val_add_eq_ite]; split <;> omega
  rw [rad_top _ hk,mul_zero]

end FCI.Bose.Loss
