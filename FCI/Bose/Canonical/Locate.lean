module

public import FCI.Bose.Canonical.OrbitTiles
public import FCI.Bose.Canonical.Peak

/-!
# Locating the maximum and moving the drift on the doubled torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Screen
variable {hp : Mild p} {D : ℝ} {P : Envelope} {f : Cell L H → ℝ} {c : Cell L H}

def Repeats (L H : ℕ) (p : ℂ → ℝ) := ∀ y j, p (y+periods (2*L) H j) = p y

theorem periodic_weaken (L H : ℕ) (x : ℂ) : Repeats L H (weaken L H x) := by
  intro y j
  simp only [weaken,windowAt,wrapped,add_sub_right_comm y _ x,small_add,
    show small (periods (2*L) H j) = wind L H j from rfl]
  have he := (Equiv.addLeft j).tsum_eq (fun i => bell (1/8192) (small (y-x)+wind L H i))
  change (∑' i, bell (1/8192) (small (y-x)+wind L H (j+i))) =
    ∑' i, bell (1/8192) (small (y-x)+wind L H i) at he
  simp only [map_add,← add_assoc] at he
  rw [he]

theorem component_periodic (t : Twist) (v : Full L H K) (i : SiteId L H) :
    Repeats L H (component t v i) := by
  intro y j
  let w := density K (unitRow i) v
  let b := mode K (unitRow i) v
  have he (x : ℂ) : component t v i x = ip (removed t w x) (removed t v x) - mass t b x := rfl
  rw [he,he,removed_move,removed_move,mass_move,ip,inner_smul_left,inner_smul_right,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm_pow,wind_norm]
  simp [ip]

theorem dissipation_periodic (t : Twist) (v : Full L H K) (f : Cell L H → ℝ) :
    Repeats L H (dissipation t v f) := by
  intro y j
  simp only [dissipation,component_periodic t v _ y j]

variable [NeZero L] [NeZero H]

theorem locate (L H : ℕ) [NeZero L] [NeZero H] (x : ℂ) :
    ∃ (i : SiteId L H) (z : ℂ) (j : Site),
      ‖z‖ ≤ Frame.span 1 1 ∧ x = Bose.tile i + z + periods (2*L) H j := by
  obtain ⟨m,hm,_⟩ := unit_lift x
  obtain ⟨i,hi⟩ := (index_bij L H).2 (cellOf (2*L) H m)
  refine ⟨i,x-Z m,Box.wind (2*L) H m,?_,?_⟩
  · simpa only [dist_zero_right] using tile_dist (rect_sub _ _ _ hm)
  have he := congrArg Z (resolve (2*L) H m)
  rw [← hi,Z_add,index_eq] at he
  rw [periods_pos,← he]
  abel

theorem locate_peak (t : Twist) (v : Full L H K) :
    ∃ (i : SiteId L H) (z : ℂ), ‖z‖ ≤ Frame.span 1 1 ∧
      Ceiling t v (mass t v (Bose.tile i + z)) := by
  have h (x : ℂ) : ∃ y ∈ dom L H, mass t v y = mass t v x := by
    obtain ⟨j,hj⟩ := cover_tile (2*L) H 0 x
    rw [zero_add] at hj
    refine ⟨_,shift_back hj,?_⟩
    have he := mass_move t v (x-periods (2*L) H j) j
    rw [sub_add_cancel] at he
    exact he.symm
  obtain ⟨x,hx,_⟩ := h 0
  obtain ⟨y,_,hy⟩ := (compact_dom L H).exists_isMaxOn ⟨x,hx⟩ (mass_cont t v).continuousOn
  obtain ⟨i,z,j,hz,hj⟩ := locate L H y
  refine ⟨i,z,hz,sq_nonneg _,fun w => ?_⟩
  obtain ⟨u,hu,hw⟩ := h w
  rw [← hw,← mass_move t v (Bose.tile i + z) j,← hj]
  exact hy hu

end FCI.Bose.Canonical
