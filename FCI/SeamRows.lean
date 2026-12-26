module

public import FCI.Seam

/-!
# Twist dependence of the projected complement and both contact rows
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh
open _root_.FCI.Frame Fock

variable {r : ℝ}

theorem seam_leak (h : Rate r) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {m : ℝ}, Clear x m →
      ∀ (t s : Twist) (i : Fin 2),
        Rooted (r/4) (2*C*exp (-(r/2)*m)) x
          ((1-lower L H t) (x,i) - (1-lower L H s) (x,i)) := by
  choose f hf using h.lower
  let M := fun i j => Harmonic.mass r (f i j)
  have hn (i j) : 0 ≤ M i j := Harmonic.mass_nn _ _
  let B := ∑ i, ∑ j, M i j
  refine ⟨B,sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j,?_⟩
  intro L H hL hH x m hx t s i
  rintro ⟨y,j⟩
  have hm : M i j ≤ B :=
    (single_le_sum (f := M i) (fun k _ => hn i k) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, M k l)
        (fun k _ => sum_nonneg fun l _ => hn k l) (mem_univ i))
  rw [Pi.sub_apply,Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_left,Box.lower,Box.lower,
    fold_entry,fold_entry]
  exact hx.entries (f := fun a => P a.1 a.2 i j) h.pos.le ⟨_,hf i j,hm⟩ s t y

theorem seam_jet (h : Rate r) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {m : ℝ}, Clear x m →
      ∀ (t s : Twist) {z : ℂ}, z ∈ tile 1 1 0 → ∀ n ≤ 1,
        Rooted (r/4) (2*C*exp (-(r/2)*m)) x (jetRow t x z n - jetRow s x z n) := by
  obtain ⟨C,hC,hc⟩ := h.shape_bound (span 1 1+1)
  refine ⟨C,hC,?_⟩
  intro L H hL hH x m hx t s z hz n hn p
  have hl : ‖z‖ ≤ span 1 1 := by simpa only [dist_zero_right] using tile_dist hz
  have he (w : ℂ) (hw : ‖w‖ ≤ span 1 1+1) :
      ‖(localRow t x p-localRow s x p) w‖ ≤ (2*C*exp (-(r/2)*m))*decay (r/4) x p.1 := by
    rw [Pi.sub_apply,local_entry,local_entry]
    exact hx.entries h.pos.le (hc _ w hw) t s p.1
  rw [Pi.sub_apply,jetRow,jetRow]
  interval_cases n
  · rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact he z (by linarith)
  · have ht := local_diff t x p
    have hs := local_diff s x p
    rw [iteratedDeriv_one,iteratedDeriv_one,← deriv_sub (ht z) (hs z)]
    exact unit_derivative (ht.sub hs) he hl

end FCI.Box.Mesh
