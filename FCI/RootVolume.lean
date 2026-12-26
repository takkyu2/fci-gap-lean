module

public import FCI.TailComm

/-!
# Polynomial moments of the square-root exponential, uniformly in volume
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Screen

def rootVolume (r : ℝ) (p : ℕ) := 49*exp r * ∑' n : ℕ, (n:ℝ)^(4+p) * exp (-r)^n

theorem rootVolume_nn (r : ℝ) (p : ℕ) : 0 ≤ rootVolume r p :=
  mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)

variable {L H : ℕ} [NeZero L] [NeZero H] {r : ℝ}

def rootShell (x y : Cell L H) := ⌊rootDist x y⌋₊ + 1

theorem shell_bounds (x y : Cell L H) :
    rootDist x y ≤ (rootShell x y:ℝ) ∧ (rootShell x y:ℝ) ≤ rootDist x y + 1 := by
  simp only [rootShell,Nat.cast_add,Nat.cast_one]
  exact ⟨(Nat.lt_floor_add_one _).le,add_le_add (Nat.floor_le (rootDist_nn ..)) le_rfl⟩

theorem shell_count (x : Cell L H) (n : ℕ) :
    ((univ.filter (fun y => rootShell x y = n)).card:ℝ) ≤ 49*(n:ℝ)^4 := by
  cases n with
  | zero => simp [rootShell]
  | succ n =>
    have hn : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have hs : (univ.filter (fun y => rootShell x y = n+1)) ⊆ inside x (((n+1:ℕ):ℝ)^2) := by
      intro y hy
      have he := (shell_bounds x y).1
      rw [(mem_filter.mp hy).2] at he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← rootDist_sq]
      exact pow_le_pow_left₀ (rootDist_nn ..) he _
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      ((inside_card x (one_le_pow₀ hn)).trans_eq (by rw [← pow_mul]))

theorem rootVolume_sum (hr : 0 < r) (p : ℕ) (x : Cell L H) :
    ∑ y, (rootDist x y)^p * attenuation r (rootDist x y) ≤ rootVolume r p := by
  let S := univ.image (rootShell x)
  have hm (y : Cell L H) (_ : y ∈ (univ : Finset (Cell L H))) :
      rootShell x y ∈ S := mem_image_of_mem _ (mem_univ _)
  have ht := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (4+p)
    (show ‖exp (-r)‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; linarith)
  rw [rootVolume,← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ht.sum_le_tsum S (fun _ _ => by positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  have hi (y) (hy : y ∈ univ.filter (fun y => rootShell x y = n)) :
      (rootDist x y)^p * attenuation r (rootDist x y) ≤
      (n:ℝ)^p * (exp r * exp (-r)^n) := by
    obtain ⟨h₁,h₂⟩ := shell_bounds x y
    rw [(mem_filter.mp hy).2] at h₁ h₂
    refine mul_le_mul (pow_le_pow_left₀ (rootDist_nn ..) h₁ _) ?_
      (attenuation_pos ..).le (by positivity)
    rw [attenuation,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h₂ hr.le]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (shell_count x n) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end FCI.Box
