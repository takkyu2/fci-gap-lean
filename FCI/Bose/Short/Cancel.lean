module

public import FCI.Cross
public import FCI.Bose.HalfFlux

/-!
# Antisymmetric finite-rate sum for two occupied levels
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short
open Matrix Box Berry

variable {n : ℕ}

theorem cancel_two (f : Fin n → Fin n → ℂ) (h : ∀ i j, f j i = -f i j) :
    ∑ i, ∑ j, filledTwo i * f i j =
    ∑ i, ∑ j, filledTwo i * (1-filledTwo j) * f i j := by
  have hz : ∑ i, ∑ j, filledTwo i * filledTwo j * f i j = 0 := by
    let S := ∑ i, ∑ j, filledTwo i * filledTwo j * f i j
    have he : S = -S := by
      unfold S
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [h i j]
      ring
    change S = 0
    linear_combination he/2
  simp only [mul_sub,mul_one,sub_mul,sum_sub_distrib,hz,sub_zero]

def crossPair (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (η : ℝ) :=
  filledTwo i * (1-filledTwo j) * antisym X Y i j / (((e j - e i)^2 + η^2 : ℝ):ℂ)

theorem cancel_internal (e : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :
    pairSum e X Y η = (2*(π:ℂ)/(2*Complex.I)) *
      ∑ i, ∑ j, crossPair e X Y i j η := by
  let f := fun i j => antisym X Y i j / (((e j - e i)^2+η^2:ℝ):ℂ)
  have h (i j) : f j i = -f i j := by
    unfold f antisym
    rw [sub_sq_comm (e i) (e j),← neg_div]
    ring
  simpa only [pairSum,crossPair,f,mul_div_assoc,Nat.cast_ofNat] using
    congrArg (fun a : ℂ => 2*(π:ℂ)/(2*Complex.I)*a) (cancel_two f h)

theorem cross_limit {e : Fin n → ℝ} {X Y U V : Matrix (Fin n) (Fin n) ℂ}
    (i j : Fin n)
    (hv : i.rev.val < 2 → j.rev.val < 2 → U i j = 0 ∧ V i j = 0)
    (hd : i.rev.val < 2 → 2 ≤ j.rev.val → e i < e j)
    (he : i.rev.val < 2 → 2 ≤ j.rev.val →
      antisym X Y i j = (((e j - e i : ℝ):ℂ))^2 * antisym U V i j) :
    Tendsto (crossPair e X Y i j) (𝓝[>] 0) (𝓝 (filledTwo i * antisym U V i j)) := by
  by_cases hi : i.rev.val < 2
  · by_cases hj : j.rev.val < 2
    · obtain ⟨hu,hw⟩ := hv hi hj
      unfold crossPair
      simp only [filledTwo,ite_eq_left hi,ite_eq_left hj,sub_self,mul_zero,zero_mul,zero_div,
        antisym,hu,hw]
      exact tendsto_const_nhds
    have hne : e j - e i ≠ 0 := (sub_pos.mpr (hd hi (not_lt.mp hj))).ne'
    have hc : ContinuousAt (crossPair e X Y i j) 0 := by
      unfold crossPair
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      rw [zero_pow (by decide),add_zero]
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hne)
    have hz : crossPair e X Y i j 0 = filledTwo i * antisym U V i j := by
      rw [crossPair,filledTwo,filledTwo,ite_eq_left hi,ite_eq_right hj,sub_zero,
        one_mul,one_mul,he hi (not_lt.mp hj),zero_pow (by decide),add_zero,Complex.ofReal_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hne)),one_mul]
    rw [← hz]
    exact hc.continuousWithinAt
  · unfold crossPair
    simp only [filledTwo,ite_eq_right hi,zero_mul,zero_div]
    exact tendsto_const_nhds


end FCI.Bose.Short
