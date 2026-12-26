module

public import FCI.SeamRows

/-!
# Detection of a zero mode at a different twist in the interior
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh
open Fock

variable {L H n : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {r C m : ℝ}

theorem seam_mode {f g : Orb (Cell L H) → ℂ} (hr : 0 < r) (hc : 0 ≤ C)
    (h : Rooted (r/4) (2*C*exp (-(r/2)*m)) x (f-g)) (v : Space L H) :
    ‖mode f v-mode g v‖ ≤ rowSum (r/4) (2*C)*exp (-(r/2)*m)*‖v‖ := by
  have he : mode f v-mode g v = mode (f-g) v := by
    simp only [mode_apply,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [he]
  exact (l1_mode (h.sum (by positivity) (by positivity)) v).trans_eq (by unfold rowSum; ring)

def SeamHit (r C : ℝ) :=
  ∀ {L H n : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {m : ℝ}, Clear x m →
    ∀ (t s : Twist) (i : Kind) {z : ℂ}, z ∈ _root_.FCI.Frame.tile 1 1 0 →
    ∀ v ∈ ground L H s n, ‖v‖ ≤ 1 → ‖hit t x i z v‖ ≤ C*exp (-r*m)

theorem seam_hit : ∃ r > 0, ∃ C ≥ (0:ℝ), SeamHit r C := by
  obtain ⟨r,h⟩ := some_rate
  obtain ⟨B,hB,hb⟩ := seam_leak h
  obtain ⟨C,hC,hc⟩ := seam_jet h
  obtain ⟨P,hP⟩ := instrument
  let U := rowSum (r/4) (2*B)
  let V := rowSum (r/4) (2*C)
  have hu : 0 ≤ U := rowSum_nn (by positivity)
  have hw : 0 ≤ V := rowSum_nn (by positivity)
  have hp := P.Mpos
  refine ⟨r/2,half_pos h.pos,U+2*V*P.M,by positivity,?_⟩
  intro L H n hL hH x m hx t s i z hz v hv hn
  have he := hit_zero (ZeroMode.aux_null hv) x i z
  rw [← sub_zero (hit ..),← he]
  rw [add_mul]
  cases i with
  | some j =>
    exact ((seam_mode h.pos hB (hb hx t s j) v).trans
      (mul_le_of_le_one_right (by change 0 ≤ U * _; positivity) hn)).trans
        (le_add_of_nonneg_right (by positivity))
  | none =>
    let f (u) := jetRow u x z 0
    let g (u) := jetRow u x z 1
    have hb' (u) : boundedRows P.M [f u,g u] := (hP.localize u x none z hz).bounded
    have hg : ‖mode (g t) v‖ ≤ P.M := (l1_mode (hb' t).tail.head v).trans
      (mul_le_of_le_one_right hp.le hn)
    have hi := (seam_mode h.pos hC (hc hx t s hz 0 (by decide)) (mode (g t) v)).trans
      (mul_le_mul_of_nonneg_left hg (by change 0 ≤ V * _; positivity))
    have hj : ‖mode (f s) (mode (g t) v)-mode (f s) (mode (g s) v)‖ ≤
        P.M*(V*exp (-(r/2)*m)) := by
      rw [← map_sub]
      exact (l1_mode (hb' s).head _).trans (mul_le_mul_of_nonneg_left
        ((seam_mode h.pos hC (hc hx t s hz 1 le_rfl) v).trans
          (mul_le_of_le_one_right (by change 0 ≤ V * _; positivity) hn)) hp.le)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mode (f s) (mode (g t) v)) _).trans ?_
    refine (add_le_add hi hj).trans (le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg hu (exp_pos _).le)))
    unfold V
    exact le_of_eq (by ring)

end FCI.Box.Mesh
