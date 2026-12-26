module

public import FCI.ChangeSum

/-!
# An area bound for arbitrary words and a small error for ground annihilators
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Grid

variable {L H N n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {b : Scan} {U : Finset ℂ}
    {t : Twist} {c : ℂ} (a : Firing P U b t N L H)
    {f : Cell L H → Word L H}

omit [NeZero L] [NeZero H] in
theorem Large.pos (h : Large U n) : 0 < n := by have := h.floor; omega

omit [NeZero L] [NeZero H] in
theorem Large.thick (h : Large U n) : 1 ≤ (radius n)^2 * (n:ℝ)⁻¹ := by
  have hp := h.pos
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ) < n)]
  nlinarith [h.big,radius_ge n]

namespace Firing

theorem field_sign (hn : Large U n) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (ha : ∀ x, Active P x (σ x) (f x)) {s : ℝ} (hs : |s| ≤ 1) :
    s * a.drive n (qfield f) v ≤ P.rateCost U * (qfield f v + sense U b t v) := by
  rw [← mul_one (P.rateCost U)]
  apply a.total hn.pos
  intro c hc
  apply a.sum_change hn.pos hc v σ (by rw [mul_one]; exact one_le_pow₀ hn.big)
    (fun u j x => P.tail x (σ x) (patch c (land u) j))
  · intro u
    rw [mul_one]
    exact (P.averaged_tail σ hn hc u).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right P.wall_nn) (sq_nonneg _))
  · intro u j x
    obtain ⟨d,he⟩ := a.shot hc j u
    rw [he]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (d.outer (ha x) v)

theorem field_abs (hn : Large U n) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (ha : ∀ x, Active P x (σ x) (f x)) :
    |a.drive n (qfield f) v| ≤ P.rateCost U * (qfield f v + sense U b t v) := by
  have hp := a.field_sign hn v σ ha (s := 1) (by norm_num)
  have hm := a.field_sign hn v σ ha (s := -1) (by norm_num)
  exact abs_le.mpr ⟨by linarith only [hm],by linarith only [hp]⟩

theorem field_le (hn : Large U n) (v : Space L H)
    (ha : ∀ x, Active P x x (f x)) (hg : ∀ g ∈ ground L H t N, ∀ x, word (f x) g = 0) :
    a.drive n (qfield f) v ≤ P.rateCost U * (n:ℝ)⁻¹ * (qfield f v + sense U b t v) := by
  rw [← one_mul (a.drive n _ v)]
  apply a.total hn.pos
  intro c hc
  apply a.sum_change hn.pos hc v (Equiv.refl _) hn.thick
    (fun u j x => P.wall x (patch c (land u) j))
  · intro u
    rw [← mul_assoc]
    exact (P.averaged_wall hn hc u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left P.outer_nn) (sq_nonneg _)) (by positivity))
  · intro u j x
    obtain ⟨d,he⟩ := a.shot hc j u
    rw [he,one_mul]
    exact d.inside (ha x) (hg d.g d.ground_mem x) v

end Firing
end FCI.Box
