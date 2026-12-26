module

public import FCI.LocalRow

/-!
# Uniform summability of the physical annihilation rows
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {r C : ℝ}

def Rooted (r C : ℝ) (x : Cell L H) (a : Orb (Cell L H) → ℂ) :=
  ∀ i, ‖a i‖ ≤ C * decay r x i.1

variable {x : Cell L H} {a : Orb (Cell L H) → ℂ}

theorem Rooted.mono (h : Rooted r C x a) {B : ℝ} (hc : C ≤ B) : Rooted r B x a :=
  fun i => (h i).trans (mul_le_mul_of_nonneg_right hc (decay_pos ..).le)

theorem Rooted.add {B : ℝ} {b : Orb (Cell L H) → ℂ}
    (h : Rooted r C x a) (hb : Rooted r B x b) :
    Rooted r (C+B) x (fun i => a i + b i) := by
  intro i
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i) (hb i))

theorem Rooted.neg (h : Rooted r C x a) : Rooted r C x (fun i => -a i) :=
  fun i => by rw [norm_neg]; exact h i

theorem Rooted.scale (h : Rooted r C x a) (s : ℂ) :
    Rooted r (‖s‖*C) x (fun i => s * a i) := by
  intro i
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

def rowSum (r C : ℝ) := C*(2 * volumeSum r)

theorem rowSum_nn {r C : ℝ} (hC : 0 ≤ C) : 0 ≤ rowSum r C :=
  mul_nonneg hC (mul_nonneg (by norm_num) (volumeSum_pos r))

theorem Rooted.sum (hr : 0 < r) (hC : 0 ≤ C) (h : Rooted r C x a) :
    ∑ i, ‖a i‖ ≤ rowSum r C := by
  apply (sum_le_sum (s := univ) fun i _ => h i).trans
  rw [← mul_sum,rowSum]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_sum hr x) (by norm_num)

theorem Rooted.weight (hr : 0 < r) (hC : 0 ≤ C) (h : Rooted r C x a) :
    weight a ≤ rowSum r C ^ 2 := by
  have hh := h.sum hr hC
  rw [Fock.weight,sq (rowSum ..)]
  have ht := rowSum_nn (r := r) hC
  apply le_trans _ (mul_le_mul_of_nonneg_left hh ht)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    ((single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans hh)
    (norm_nonneg _)

theorem Rooted.mode_sq (hr : 0 < r) (hC : 0 ≤ C) (h : Rooted r C x a) (v : Space L H) :
    ‖mode a v‖^2 ≤ rowSum r C ^ 2 * ‖v‖^2 :=
  (Fock.bound a v).trans (mul_le_mul_of_nonneg_right (h.weight hr hC) (sq_nonneg _))

theorem Rate.projections (h : Rate r) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (x : Cell L H) (i : Fin 2),
      Rooted (r/2) C x (Box.lower L H t (x,i)) ∧
      Rooted (r/2) C x ((1-Box.lower L H t) (x,i)) := by
  choose f hf using h.lower
  let M := fun i j => Harmonic.mass r (f i j)
  have hn (i j) : 0 ≤ M i j := Harmonic.mass_nn _ _
  let B := ∑ i, ∑ j, M i j
  have hb : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
  refine ⟨1+B,by positivity,fun {L H} _ _ t x i => ?_⟩
  have hp : Rooted (r/2) B x (Box.lower L H t (x,i)) := by
    rintro ⟨y,j⟩
    rw [Box.lower,fold_entry]
    have hm : M i j ≤ B :=
      (single_le_sum (f := M i) (fun k _ => hn i k) (mem_univ j)).trans
        (single_le_sum (f := fun k => ∑ l, M k l)
          (fun k _ => sum_nonneg fun l _ => hn k l) (mem_univ i))
    rw [mul_comm B]
    exact entry_decay (f := fun s => P s.1 s.2 i j) h.pos.le ⟨_,hf i j,hm⟩ t x y
  refine ⟨hp.mono (by linarith),?_⟩
  have hi : Rooted (r/2) 1 x ((1 : Hopping (Cell L H)) (x,i)) := by
    intro p
    by_cases he : (x,i) = p
    · subst p
      simp [decay]
    · rw [Matrix.one_apply_ne he,norm_zero,one_mul]
      exact (decay_pos ..).le
  simpa only [Matrix.sub_apply,sub_eq_add_neg,Rooted] using hi.add hp.neg

end FCI.Box
