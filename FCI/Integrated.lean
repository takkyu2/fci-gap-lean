module

public import FCI.Kernel

/-!
# Gaussian contact form on a fundamental rectangle

The measure of charge two is 2/π times planar Lebesgue measure. We verify
integrability and use the countable family of translated rectangles to
upgrade almost everywhere vanishing to pointwise vanishing.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory Metric
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem compact_tile (L H : ℕ) (t : ℂ) : IsCompact (tile L H t) := by
  rw [isCompact_iff_isClosed_bounded]
  constructor
  · exact (isClosed_Icc.prod isClosed_Icc).preimage
      (Complex.continuous_re.prodMk Complex.continuous_im)
  · exact (isBounded_closedBall (x := t) (r := span L H)).subset
      (fun _ hw => mem_closedBall.mpr (tile_dist hw))

theorem shift_back {z w : ℂ} (hw : w ∈ tile L H z) : w-z ∈ tile L H 0 := by
  rw [mem_tile] at *
  simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]
  constructor <;> constructor <;> linarith

def density (θ : Twist) (ψ : State (Orb (Cell L H))) (z : ℂ) : ℝ :=
  exp (-2*‖z‖^2) * ‖Jets.pair (row θ) ψ z‖^2

def contact (θ : Twist) (ψ : State (Orb (Cell L H))) : ℝ :=
  2 / π * ∫ z in tile L H 0, density θ ψ z

theorem density_continuous (θ : Twist) (ψ : State (Orb (Cell L H))) :
    Continuous (density θ ψ) := by
  have hh := (pair_diff (row_diff θ) ψ).continuous
  unfold density
  fun_prop

theorem density_nonneg (θ : Twist) (ψ : State (Orb (Cell L H))) : 0 ≤ density θ ψ :=
  fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem density_periodic (θ : Twist) (ψ : State (Orb (Cell L H))) (z : ℂ) (j : Site) :
    density θ ψ (z+Z (turn L H j)) = density θ ψ z := by
  rw [density, density, shift_pair, norm_smul, norm_pow, twist_norm, mul_pow,
    ← exp_nat_mul, ← exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem density_integrable (θ : Twist) (ψ : State (Orb (Cell L H))) :
    IntegrableOn (density θ ψ) (tile L H 0) :=
  ContinuousOn.integrableOn_compact (compact_tile ..) (density_continuous θ ψ).continuousOn

theorem contact_nonneg (θ : Twist) (ψ : State (Orb (Cell L H))) :
    0 ≤ contact θ ψ :=
  mul_nonneg (by positivity) (integral_nonneg (density_nonneg θ ψ))

variable [NeZero L] [NeZero H]

theorem periodic_zero {f : ℂ → ℝ} (hf : Continuous f)
    (hp : ∀ z j, f (z+Z (turn L H j)) = f z)
    (h : f =ᵐ[volume.restrict (tile L H 0)] 0) : f = 0 := by
  apply Measure.eq_of_ae_eq (μ := volume) _ hf continuous_zero
  have he : ∀ᵐ z : ℂ, z ∈ tile L H 0 → f z = 0 :=
    (ae_restrict_iff' (compact_tile L H 0).measurableSet).mp h
  have hw : ∀ᵐ w : ℂ, ∀ j, w - Z (turn L H j) ∈ tile L H 0 → f (w - Z (turn L H j)) = 0 :=
    ae_all_iff.mpr fun j =>
      (measurePreserving_sub_right volume (Z (turn L H j))).quasiMeasurePreserving.ae he
  filter_upwards [hw] with w hw
  obtain ⟨j,hj⟩ := cover_tile L H 0 w
  rw [zero_add] at hj
  have hx := hp (w-Z (turn L H j)) j
  rw [sub_add_cancel] at hx
  exact hx.trans (hw j (shift_back hj))

theorem contact_zero :
    contact θ ψ = 0 ↔ ∀ z, Jets.pair (row θ) ψ z = 0 := by
  rw [contact, mul_eq_zero, or_iff_right (by positivity : (2:ℝ)/π ≠ 0),
    integral_eq_zero_iff_of_nonneg (density_nonneg θ ψ) (density_integrable θ ψ)]
  constructor
  · intro hh z
    have he := congrFun (periodic_zero (density_continuous θ ψ)
      (density_periodic θ ψ) hh) z
    simpa [density] using he
  · intro h
    exact Filter.Eventually.of_forall fun z => by simp [density,h]

theorem dense_contact {n : ℕ} (hsize : L*H+12 < 4*n) (hn : AtLeast n ψ) (h : Low θ ψ) :
    samples (lower L H θ) ψ = 0 ↔ contact θ ψ = 0 :=
  (N4 hsize hn h).trans contact_zero.symm

end FCI.Box
