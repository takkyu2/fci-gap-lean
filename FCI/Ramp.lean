module

public import FCI.Pull
public import FCI.FilterChange

/-!
# Spectral transport along a line of Hamiltonians
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ : ℝ} (b : Window Δ) {W : Obs E}

def ramp (H W : Obs E) (s : ℝ) := H + s • W
def drive (H W : Obs E) (s : ℝ) := transport b (ramp H W s) W
def track (H W : Obs E) (s : ℝ) := ordered (drive b H W) s
def rotate (H W : Obs E) (s : ℝ) := pull (track b H W s) (ramp H W s)
def piece (H W : Obs E) (s : ℝ) (A : Obs E) :=
  pull (track b H W s) (filtered b (ramp H W s) A)

omit [FiniteDimensional ℂ E] in
theorem ramp_deriv (H W : Obs E) (s : ℝ) : HasDerivAt (ramp H W) W s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const W).const_add H

variable (h : star H = H) (w : star W = W)
include h w

theorem ramp_self (s : ℝ) : star (ramp H W s) = ramp H W s := by
  rw [ramp,star_add,star_smul,h,w,star_trivial]

theorem drive_driven : Driven (drive b H W) (‖W‖*b.mass) :=
  ⟨transport_cont b (continuous_iff_continuousAt.mpr fun s => (ramp_deriv H W s).continuousAt)
    (ramp_self h w) W,fun s => transport_skew b (ramp_self h w s) w,
    fun s => primitive_mass b (ramp_self h w s) W⟩

theorem track_unit (s : ℝ) : track b H W s ∈ unitary (Obs E) := (drive_driven b h w).unit s

theorem track_init : track b H W 0 = 1 := (drive_driven b h w).init

theorem rotate_init : rotate b H W 0 = H := by
  rw [rotate,track_init b h w,pull_one,ramp,zero_smul,add_zero]

theorem rotate_self (s : ℝ) : star (rotate b H W s) = rotate b H W s := by
  rw [rotate,pull_star,ramp_self h w]

theorem piece_self (s : ℝ) (ha : star A = A) :
    star (piece b H W s A) = piece b H W s A := by
  rw [piece,pull_star,filtered_self b (ramp_self h w s) ha]

theorem piece_eq (s : ℝ) (A : Obs E) :
    piece b H W s A = filtered b (rotate b H W s) (pull (track b H W s) A) :=
  pull_filtered b (track_unit b h w s) (ramp_self h w s) A

theorem piece_sum {I : Type*} [Fintype I] (Y : I → Obs E) (s : ℝ) :
    piece b H W s (∑ i, Y i) = ∑ i, piece b H W s (Y i) := by
  simp only [piece,filtered_sum b (ramp_self h w s),map_sum]

theorem rotate_deriv (hd : 0 < Δ) (s : ℝ) :
    HasDerivAt (rotate b H W) (piece b H W s W) s := by
  have he := (drive_driven b h w).pull_deriv (ramp_deriv H W s)
  rw [show W + (ramp H W s * drive b H W s - drive b H W s * ramp H W s) =
      filtered b (ramp H W s) W from transport_comm b hd (ramp_self h w s) W] at he
  exact he

end FCI.Flow
