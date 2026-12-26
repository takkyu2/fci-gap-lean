module

public import FCI.GridMass
public import FCI.Supply

/-!
# Net charge available on physical disks

The same expression controls a successful changePatch and the derivative
counting inequality. Collisions on winding around the torus are excluded
explicitly before passing to countIn.
-/

@[expose] public section
noncomputable section
open Finset Real Metric
namespace FCI.Box
open Fock Grid
open _root_.FCI.Frame (Z Z_injective Site)

variable {L H n : ℕ} {c : ℂ}

def gain (b : Scan) (S : Finset (Cell L H)) (v : Space L H) :=
  ((S.card:ℝ)/3 - b.p) * ‖v‖^2 - countIn (sites S) v

def patch (c : ℂ) (y : Site → Cell L H) (j : ℕ) :=
  (disk c (D*j)).image y

theorem count_sites (S : Finset (Cell L H)) (v : Space L H) :
    countIn (sites S) v = ∑ x ∈ S, densityAt x v := by
  simp only [countIn,sites,sum_product,Fin.sum_univ_two,densityAt]

theorem mix_gain (b : Scan) (y : Site → Cell L H) (v : Space L H)
    (hy : Set.InjOn y ↑(disk c (radius n))) :
    ∑ j ∈ shells n, Grid.factor j * gain b (patch c y j) v =
    (∑ z ∈ disk c (radius n), mix c n z * missing (y z) v) -
      (∑ j ∈ shells n, Grid.factor j) * b.p * ‖v‖^2 := by
  rw [mix_sum (fun z => missing (y z) v),sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hinj := hy.mono (show ↑(disk c (D*j)) ⊆ (↑(disk c (radius n)) : Set Site) from
    coe_subset.mpr (Grid.mono _ (subradius hj)))
  rw [gain,count_sites,patch,card_image_of_injOn hinj,sum_image hinj]
  simp only [missing,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

def fine (b : Scan) (c : ℂ) (n : ℕ) (K : ℝ) (θ : Twist) (y : Site → Cell L H)
    (f : ℂ → Space L H) (z : Site) :=
  (K * fee b f (y z) (Z z) + mix c n z * loss θ (y z) (f c))/4

theorem disk_deficit (b : Scan) (hc : c ∉ Set.range Z) (hn : 1000 ≤ n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], 3 ≤ L → 3 ≤ H →
      ∀ (θ : Twist) (y : Site → Cell L H) (f : ℂ → Space L H),
      Set.InjOn y ↑(disk c (radius n)) → Differentiable ℂ f →
      (radius n)^2/300 * ‖f c‖^2 ≤
        (∑ j ∈ shells n, Grid.factor j * gain b (patch c y j) (f c)) +
        exp (-(2*ceiling b n)) * edgeState c (radius n) f +
        ∑ z ∈ disk c (radius n), fine b c n K θ y f z := by
  have hr : 0 < radius n := radius_pos (by omega)
  have hz (z) (h : z ∈ disk c (radius n)) : Z z ∈ closedBall c |radius n| := by
    rw [mem_closedBall,dist_comm,abs_of_pos hr]
    exact mem_disk.mp h
  obtain ⟨K,hK,h⟩ := weighted_deficit b hr (unit_le b hn) Z_injective hz
    (fun z _ => mix_nn c n z) (fun _ h => mix_log hc h) (room b c hn)
  refine ⟨K,hK,fun {L H} _ _ hL hH θ y f hy hf => ?_⟩
  rw [mix_gain _ _ _ hy]
  have hu := mul_le_mul_of_nonneg_right (net b c hn) (sq_nonneg ‖f c‖)
  unfold mass at hu
  unfold fine
  linarith only [hu,h hL hH θ y f hf]

end FCI.Box
