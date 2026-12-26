module

public import FCI.DiagonalLoss

/-!
# A two-dimensional logarithmic cutoff built from dyadic ramps

Both the centre of the hole and displacements are measured in the
physical torus. The estimates hold even if the largest ramp wraps.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Screen
open _root_.FCI.Frame (Z Site)
open Grid

variable {L H : ℕ} [NeZero L] [NeZero H] {R r : ℝ}

def inside (u : Cell L H) (R : ℝ) := univ.filter fun x => sep u x ≤ R

theorem inside_card (u : Cell L H) (hR : 1 ≤ R) :
    ((inside u R).card:ℝ) ≤ 49*R^2 := by
  have h : inside u R ⊆ (disk 0 R).image (land u) := by
    intro x hx
    refine mem_image.mpr ⟨short (x-u),mem_disk.mpr ?_,by rw [land,short_projects]; abel⟩
    rw [dist_zero_left]
    exact (mem_filter.mp hx).2
  exact (Nat.cast_le.mpr ((card_le_card h).trans card_image_le)).trans
    (square_bound hR (by rw [norm_zero]; linarith))

def ramp (u : Cell L H) (R : ℝ) (x : Cell L H) : ℝ :=
  max 0 (min 1 (2 - sep u x/R))

theorem ramp_ok (u x : Cell L H) (R : ℝ) : ramp u R x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem ramp_full {u x : Cell L H} (hr : 0 < R) (hx : sep u x ≤ R) :
    ramp u R x = 1 := by
  rw [ramp,min_eq_left (by linarith [(div_le_one hr).mpr hx]),max_eq_right zero_le_one]

theorem ramp_off {u x : Cell L H} (hr : 0 < R) (hx : x ∉ inside u (2*R)) :
    ramp u R x = 0 := by
  have he : 2*R < sep u x := lt_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [ramp,max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr he.le)))]

theorem ramp_lip (u x y : Cell L H) (hr : 0 < R) :
    |ramp u R x - ramp u R y| ≤ sep x y/R := by
  have hh : |sep u x - sep u y| ≤ sep x y := by
    rw [abs_le]
    constructor <;> linarith [sep_tri u x y,sep_tri u y x,sep_symm x y]
  have ht : |(2-sep u x/R)-(2-sep u y/R)| ≤ sep x y/R := by
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr,abs_sub_comm]
    exact div_le_div_of_nonneg_right hh hr.le
  unfold ramp
  generalize 2 - sep u x / R = a, 2 - sep u y / R = b at *
  rw [abs_le] at ht ⊢
  have hn := div_nonneg (sep_nn x y) hr.le
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

def shell (R : ℝ) (k : ℕ) := R * 2^k

omit [NeZero L] [NeZero H] in
theorem shell_ge (hr : 0 ≤ R) (k : ℕ) : R ≤ shell R k :=
  le_mul_of_one_le_right hr (one_le_pow₀ (by norm_num))

omit [NeZero L] [NeZero H] in
theorem shell_mono (hr : 0 ≤ R) {k j : ℕ} (hk : k ≤ j) : shell R k ≤ shell R j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) hr

def base (u : Cell L H) (R : ℝ) (n : ℕ) (x : Cell L H) :=
  (∑ k ∈ range n, ramp u (shell R k) x) / n

theorem base_ok (u x : Cell L H) (R : ℝ) {n : ℕ} (hn : 0 < n) :
    base u R n x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (ramp_ok ..).1) (Nat.cast_nonneg _),
    (div_le_one (by positivity : 0 < (n:ℝ))).mpr ?_⟩
  simpa using sum_le_card_nsmul (range n) _ _ (fun k _ => (ramp_ok u x (shell R k)).2)

theorem base_full {u x : Cell L H} (hr : 0 < R) {n : ℕ} (hn : 0 < n) (hx : sep u x ≤ R) :
    base u R n x = 1 := by
  have he (k) := ramp_full (hr.trans_le (shell_ge hr.le k)) (hx.trans (shell_ge hr.le k))
  simp [base,he,hn.ne']

theorem base_off {u x : Cell L H} (hr : 0 < R) {n : ℕ}
    (hx : x ∉ inside u (2*shell R n)) : base u R n x = 0 := by
  rw [base,sum_eq_zero,zero_div]
  intro k hk
  apply ramp_off (hr.trans_le (shell_ge hr.le k))
  intro he
  exact hx (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans
    (mul_le_mul_of_nonneg_left (shell_mono hr.le (mem_range.mp hk).le) (by norm_num))⟩)

end FCI.Box.Screen
