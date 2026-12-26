module

public import FCI.Bose.Bloch
public import FCI.Bose.Mode
public import FCI.Parent

/-!
# The physical two-orbital hard-core Hamiltonian at all real twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix
open scoped ComplexOrder

open Box
variable [NeZero L] [NeZero H] {N n : ℕ} {θ : Twist} {ψ : Space L H}

def plane (L H : ℕ) (θ : Twist) := Box.fold L H θ band
theorem plane_proj (θ : Twist) : Projector (plane L H θ) := by
  have h' (k : Cell L H) : Projector (fibre θ band k) := band_proj _ _
  constructor
  · unfold plane Box.fold
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, blocks_adj,
      show (fun k : Cell L H => (fibre θ band k)ᴴ) = fibre θ band from funext fun k => (h' k).symm,
      ← Matrix.mul_assoc]
  · unfold plane Box.fold
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (U L H θ * _),
      ← Matrix.mul_assoc (U L H θ)ᴴ, unitary', one_mul,
      Matrix.mul_assoc (U L H θ) (blocks _) (blocks _), blocks_mul]
    rw [show (fun k : Cell L H => fibre θ band k * fibre θ band k) = fibre θ band from
      funext fun k => (h' k).idem]

theorem plane_rank (θ : Twist) : (plane L H θ).rank = L*H := by
  suffices h' : ((plane L H θ).rank : ℂ) = (L:ℂ)*H by exact_mod_cast h'
  rw [rank_of_proj (plane_proj θ), plane, Box.fold, Matrix.trace_mul_cycle,
    unitary', one_mul, blocks_trace]
  simp [fibre, band_trace, Cell]

theorem kin_lb (θ : Twist) :
    (kin L H θ - (2:ℂ) • (1-plane L H θ)).PosSemidef := by
  have h' := blocks_pos (fun k : Cell L H => fibre θ kinetic k - (2:ℂ) • (1 - fibre θ band k))
    (fun _ => kinetic_lower _ _)
  rw [blocks_sub, blocks_smul, blocks_sub, blocks_one] at h'
  have hb := h'.mul_mul_conjTranspose_same (U L H θ)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    mul_one, Matrix.sub_mul, Box.unitary] at hb
  exact hb

theorem kin_hermitian (θ : Twist) : (kin L H θ).IsHermitian := by
  have hd := (kin_lb (L := L) (H := H) θ).isHermitian.eq
  rw [conjTranspose_sub, conjTranspose_smul, star_ofNat, (plane_proj θ).compl.symm] at hd
  exact sub_left_injective hd

theorem hard_hermitian (θ : Twist) (μ : ℝ) (N₀ : ℕ) :
    LinearMap.adjoint (hard L H θ μ N₀) = hard L H θ μ N₀ :=
  spin_adj (kin_hermitian θ) _ _

theorem kin_project (θ : Twist) : kin L H θ * plane L H θ = 0 := by
  have hz : (fun k : Cell L H => fibre θ kinetic k * fibre θ band k) = fun _ => 0 := by
    funext k
    rw [fibre, fibre, kinetic, Matrix.smul_mul, Matrix.sub_mul, one_mul,
      (band_proj _ _).idem, sub_self, smul_zero]
  have h0 : blocks (fun _ : Cell L H => (0:Two)) = 0 := by
    ext; simp [blocks]
  unfold kin plane Box.fold
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (U L H θ * _),
    ← Matrix.mul_assoc (U L H θ)ᴴ, unitary', one_mul,
    Matrix.mul_assoc (U L H θ) (blocks _) (blocks _), blocks_mul, hz, h0,
    Matrix.mul_zero, Matrix.zero_mul]

theorem upper_cost (θ : Twist) (ψ : Space L H) :
    2 * energy (hop (1-plane L H θ)) ψ ≤ energy (hop (kin L H θ)) ψ :=
  lift_lb (by simpa only [Complex.ofReal_ofNat] using kin_lb θ) ψ

theorem kernel (θ : Twist) (ψ : Space L H) :
    hop (kin L H θ) ψ = 0 ↔ Low (plane L H θ) ψ := by
  constructor
  · intro h
    have hu := upper_cost θ ψ
    rw [show energy (hop (kin L H θ)) ψ = 0 by simp [energy,h]] at hu
    apply (empty_upper (plane_proj θ)).mp
    have hp : 0 ≤ energy (hop (1-plane L H θ)) ψ := by
      rw [projector_count (plane_proj θ).compl]
      exact sum_nonneg fun _ _ => sq_nonneg _
    linarith
  intro h
  exact hop_mul_zero (by rw [Matrix.mul_sub,mul_one,kin_project,sub_zero]) h

theorem kernel_fixed (hn : Sector N ψ) (μ : ℝ) :
    hard L H θ μ N ψ = 0 ↔ Low (plane L H θ) ψ := by
  rw [hard,spin_fixed hn,kernel]

end FCI.Bose
