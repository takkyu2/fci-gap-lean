module

public import FCI.LocalWord

/-!
# Counting shells that separate two torus cells

One lift of the earlier point, translated by a shortest torus displacement,
is a valid lift of the later point. This bound needs no injectivity.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Grid
open _root_.FCI.Frame (Site Z Z_add)

theorem square_bound {c : ℂ} {R : ℝ} (h : 1 ≤ R) (hc : ‖c‖ ≤ R) :
    ((disk c R).card:ℝ) ≤ 49 * R^2 := by
  let b := ⌈2*R⌉₊
  let I := Icc (-(b:ℤ)) (b:ℤ)
  have hi (z : ℤ) (hz : (z.natAbs:ℝ) ≤ 2*R) : z ∈ I := by
    have he : z.natAbs ≤ b := Nat.cast_le.mp (hz.trans (Nat.le_ceil _))
    rw [mem_Icc]
    omega
  have ha : disk c R ⊆ I ×ˢ I := by
    intro z hz
    have he : ‖Z z‖ ≤ 2*R := by
      linarith only [hc,mem_disk.mp hz,dist_comm c (Z z),norm_le_norm_sub_add (Z z) c,
        dist_eq_norm (Z z) c]
    exact mem_product.mpr ⟨hi _ ((component_bound z).1.trans he),hi _ ((component_bound z).2.trans he)⟩
  have he : I.card = 2*b+1 := by rw [Int.card_Icc]; omega
  have ht : (b:ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by linarith)
  have hb : (I.card:ℝ) ≤ 7*R := by rw [he]; push_cast; linarith
  apply (Nat.cast_le.mpr (card_le_card ha)).trans
  rw [card_product,Nat.cast_mul]
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) I.card) hb]

variable {n j k L H : ℕ} [NeZero L] [NeZero H] {c : ℂ} {U : Finset ℂ}

omit [NeZero L] [NeZero H] in
theorem Large.big (h : Large U n) : 1 ≤ radius n :=
  le_trans (by exact_mod_cast (show 1 ≤ n by have := h.floor; omega)) (radius_ge n)

omit [NeZero L] [NeZero H] in
theorem Large.area (h : Large U n) (hc : c ∈ U) :
    ((disk c (radius n)).card:ℝ) ≤ 49 * (radius n)^2 :=
  square_bound h.big (by linarith [h.cover c hc,norm_nonneg c])

def fullDisk (u : Cell L H) (c : ℂ) (n : ℕ) :=
  (disk c (radius n)).image (land u)

theorem Large.full (h : Large U n) (hc : c ∈ U) (u : Cell L H) :
    ((fullDisk u c n).card:ℝ) ≤ 49 * (radius n)^2 :=
  (Nat.cast_le.mpr card_image_le).trans (h.area hc)

theorem patch_sub (u : Cell L H) (c : ℂ) (hj : j ∈ shells n) :
    patch c (land u) j ⊆ fullDisk u c n :=
  image_mono (land u) (Grid.mono c (subradius hj))

theorem separated {u p q : Cell L H}
    (hp : p ∈ patch c (land u) j) (hq : q ∉ patch c (land u) k) :
    D*k < D*j + sep p q := by
  obtain ⟨z,hz,hp⟩ := mem_image.mp hp
  let s := short (q-p)
  have he : land u (z+s) = q := by
    unfold land at hp
    rw [land,map_add,← add_assoc,hp,show cellOf L H s = q-p from short_projects _]
    abel
  have hx : D*k < dist c (Z (z+s)) :=
    lt_of_not_ge fun h => hq (mem_image.mpr ⟨_,mem_disk.mpr h,he⟩)
  refine hx.trans_le ((dist_triangle _ (Z z) _).trans (add_le_add (mem_disk.mp hz) ?_))
  rw [Z_add,dist_self_add_right]
  exact le_rfl

def crossings (u p q : Cell L H) (c : ℂ) (n : ℕ) :=
  (shells n).filter fun j => p ∈ patch c (land u) j ∧ q ∉ patch c (land u) j

theorem crossing_card (u p q : Cell L H) (c : ℂ) (n : ℕ) :
    ((crossings u p q c n).card:ℝ) ≤ 1+sep p q := by
  let V := crossings u p q c n
  by_cases hv : V.Nonempty
  · let j := V.min' hv
    let k := V.max' hv
    have hj : j ∈ V := min'_mem _ _
    have hk : k ∈ V := max'_mem _ _
    have hjk : j ≤ k := le_max' _ _ hj
    have he : V ⊆ Icc j k := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hs := separated (mem_filter.mp hj).2.1 (mem_filter.mp hk).2.2
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    rw [Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    linarith only [hs,mul_nonneg (sub_nonneg.mpr D_gt.le)
      (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k))]
  · change (V.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (sep_nn _ _)

theorem crossing_cost (hn : 0 < n) (u p q : Cell L H) (c : ℂ) :
    ∑ j ∈ crossings u p q c n, Grid.factor j ≤ (1+sep p q) * (n:ℝ)⁻¹ := by
  have ht : 0 < (n:ℝ) := by positivity
  apply (sum_le_card_nsmul _ _ ((n:ℝ)⁻¹) (fun j hj =>
    inv_anti₀ ht (by linarith [(Nat.cast_le (α := ℝ)).mpr (mem_shells.mp (mem_filter.mp hj).1).1]))).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (crossing_card ..) (by positivity)

end FCI.Box
