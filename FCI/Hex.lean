module

public import FCI.Lattice
public import FCI.Jensen
import Mathlib.Tactic.FinCases

/-!
# A finite lower bound for Jensen mass on half the triangular lattice

The six half-open edges of radius r give 6r distinct sites. The linear
minorant of the logarithm yields the exact polynomial N³ − N.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Frame

abbrev Edge := ℕ × ℕ × Fin 6

def node : Edge → Site
  | (r,j,0) => ((r:ℤ)-j, j)
  | (r,j,1) => (-(j:ℤ), r)
  | (r,j,2) => (-(r:ℤ), (r:ℤ)-j)
  | (r,j,3) => ((j:ℤ)-r, -(j:ℤ))
  | (r,j,4) => (j, -(r:ℤ))
  | (r,j,5) => (r, (j:ℤ)-r)

def patch (N : ℕ) : Finset Edge :=
  (range N ×ˢ (range N ×ˢ univ)).filter fun t => t.2.1 < t.1

theorem on_patch {N : ℕ} {t : Edge} :
    t ∈ patch N ↔ t.1 < N ∧ t.2.1 < t.1 := by
  simp [patch]
  omega

set_option maxHeartbeats 1200000 in
theorem node_inj (N : ℕ) : Set.InjOn node (↑(patch N)) := by
  rintro ⟨r,j,u⟩ hu ⟨s,k,v⟩ hv h
  simp only [mem_coe, on_patch] at hu hv
  fin_cases u <;> fin_cases v <;> simp [node] at h ⊢ <;> omega

theorem node_m {N : ℕ} {t : Edge} (ht : t ∈ patch N) :
    (m (node t):ℝ) ≤ (t.1:ℝ)^2 := by
  have e : (m (node t):ℤ) = (t.1:ℤ)^2 - t.2.1*((t.1:ℤ)-t.2.1) := by
    rw [m_cast]
    obtain ⟨r,j,u⟩ := t
    fin_cases u <;> simp [node] <;> ring
  have hl : (t.2.1:ℤ) ≤ t.1 := by exact_mod_cast (on_patch.mp ht).2.le
  have he : (m (node t):ℤ) ≤ (t.1:ℤ)^2 := by
    rw [e]
    exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
  exact_mod_cast he

def halfNode (t : Edge) : ℂ := Z (node t)/2
def step := a/2

theorem step_pos : 0 < step := half_pos a_pos
theorem step_sq : step^2 = g/4 := by unfold step; rw [div_pow, a_sq]; norm_num

theorem half_inj (N : ℕ) : Set.InjOn halfNode (↑(patch N)) := by
  intro t ht s hs h
  exact node_inj N ht hs (Z_injective (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0) |>.mp h))

theorem node_bound {N : ℕ} {t : Edge} (ht : t ∈ patch N) :
    ‖halfNode t‖ ≤ step * t.1 := by
  have he := mul_le_mul_of_nonneg_left (node_m ht) g_pos.le
  have h := a_pos
  rw [halfNode, norm_div, Complex.norm_ofNat, step, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ a*t.1),
    Z_norm, mul_pow, a_sq]
  exact he

theorem cost (N : ℕ) : ∑ t ∈ patch N, ((N:ℝ)-t.1) = (N:ℝ)^3-N := by
  have s : ∀ n : ℕ, ∑ r ∈ range n, (r:ℝ)*6*((n:ℝ)-r) = (n:ℝ)^3-n := by
    have aux : ∀ n : ℕ, ∑ r ∈ range n, (r:ℝ)*6 = 3*(n:ℝ)*((n:ℝ)-1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      have he (r : ℕ) : (r:ℝ)*6*((n:ℝ)+1-r) = r*6*((n:ℝ)-r) + (r:ℝ)*6 := by ring
      simp only [he, sum_add_distrib, ih, aux]
      ring
  rw [← s N, patch, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_product]
  have h : (range N).filter (· < r) = range r := by
    ext j
    simp
    have := mem_range.mp hr
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [mul_ite, mul_zero, ← sum_filter, h, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

def radius (N : ℕ) (c : ℂ) := step * N + ‖c‖

theorem radius_pos {N : ℕ} (hN : 0 < N) (c : ℂ) : 0 < radius N c :=
  add_pos_of_pos_of_nonneg (mul_pos step_pos (by exact_mod_cast hN)) (norm_nonneg _)

theorem node_mem {N : ℕ} {t : Edge} (ht : t ∈ patch N) (c : ℂ) :
    halfNode t ∈ closedBall c |radius N c| := by
  have h := (on_patch.mp ht).1
  rw [mem_closedBall, abs_of_pos (radius_pos (Nat.zero_le _ |>.trans_lt h) c), radius,
    dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add_left ((node_bound ht).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) step_pos.le)) _)

theorem log_minor {R : ℝ} (hr : 0 < R) {c z : ℂ} (hc : c ≠ z) :
    R - ‖c-z‖ ≤ R * FCI.logWeight c R z := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  have h := Real.log_le_sub_one_of_pos (div_pos hn hr)
  rw [Real.log_div hn.ne' hr.ne'] at h
  rw [FCI.logWeight, ← div_eq_mul_inv, Real.log_div hr.ne' hn.ne']
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_sub R (_ / R) 1, mul_div_cancel₀ _ hr.ne'] at h'
  linarith

theorem log_lower {N : ℕ} (hN : 0 < N) {c : ℂ}
    (hne : ∀ t ∈ patch N, c ≠ halfNode t) :
    step * ((N:ℝ)^3-N) ≤
      radius N c * ∑ t ∈ patch N, FCI.logWeight c (radius N c) (halfNode t) := by
  rw [← cost, mul_sum, mul_sum]
  refine sum_le_sum fun t ht => ?_
  apply le_trans _ (log_minor (radius_pos hN c) (hne t ht))
  unfold radius
  linarith [norm_sub_le c (halfNode t), node_bound ht]

end FCI.Frame
