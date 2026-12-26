module

public import FCI.Fourier

/-!
# Unprojected physical parent in a finite twisted box

The projection below is used to prove estimates. Only the one-particle
symbol h, the two physical number operators and the chemical shift enter H.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace FCI.Box

open _root_.FCI.Frame Fock

section Blocks
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem blocks_adj (A : X → Two) : (blocks A)ᴴ = blocks (fun k => (A k)ᴴ) := by
  apply Matrix.ext
  rintro ⟨k,i⟩ ⟨l,j⟩
  by_cases h : k = l
  · subst l; simp [blocks]
  · simp [blocks,h,Ne.symm h]

theorem blocks_mul (A B : X → Two) :
    blocks A * blocks B = blocks (fun k => A k * B k) := by
  apply Matrix.ext
  rintro ⟨k,i⟩ ⟨l,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single k]
  · by_cases h : k = l <;> simp [blocks,h,Matrix.mul_apply]
  · intro s _ hs
    simp [blocks,Ne.symm hs]
  · simp

theorem blocks_pos (A : X → Two) (hp : ∀ k, (A k).PosSemidef) : (blocks A).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · show (blocks A)ᴴ = blocks A
    rw [blocks_adj]
    exact congrArg blocks (funext fun k => (hp k).isHermitian.eq)
  intro v
  have hb (k : X) (i : Fin 2) :
      (blocks A *ᵥ v) (k,i) = (A k *ᵥ (fun j => v (k,j))) i := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_eq_single k]
    · simp [blocks, mulVec, dotProduct]
    · intro s _ hs
      simp [blocks,Ne.symm hs]
    · simp
  rw [dotProduct, Fintype.sum_prod_type]
  apply sum_nonneg
  intro k _
  simp only [hb, Pi.star_apply]
  exact (hp k).dotProduct_mulVec_nonneg (fun j => v (k,j))

omit [Fintype X] in
theorem blocks_one : blocks (fun _ : X => 1) = 1 := by
  apply Matrix.ext
  rintro ⟨k,i⟩ ⟨l,j⟩
  by_cases h : k = l <;> simp [blocks, Matrix.one_apply, h]

omit [Fintype X] in
theorem blocks_sub (A B : X → Two) :
    blocks (fun k => A k - B k) = blocks A - blocks B := by
  apply Matrix.ext
  intro p q
  by_cases h : p.1 = q.1 <;> simp [blocks, h]

omit [Fintype X] in
theorem blocks_smul (a : ℂ) (A : X → Two) :
    blocks (fun k => a • A k) = a • blocks A := by
  apply Matrix.ext
  intro p q
  by_cases h : p.1 = q.1 <;> simp [blocks, h]

theorem blocks_trace (A : X → Two) : (blocks A).trace = ∑ k, (A k).trace := by
  simp [trace, Fintype.sum_prod_type, blocks]

end Blocks

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem lower_proj (θ : Twist) : Projector (lower L H θ) := by
  have h' (k : Cell L H) : Projector (fibre θ P k) := P_proj _ _
  constructor
  · unfold lower fold
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, blocks_adj,
      show (fun k : Cell L H => (fibre θ P k)ᴴ) = fibre θ P from funext fun k => (h' k).symm,
      ← Matrix.mul_assoc]
  · unfold lower fold
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (U L H θ * _),
      ← Matrix.mul_assoc (U L H θ)ᴴ, unitary', one_mul,
      Matrix.mul_assoc (U L H θ) (blocks _) (blocks _), blocks_mul]
    rw [show (fun k : Cell L H => fibre θ P k * fibre θ P k) = fibre θ P from
      funext fun k => (h' k).idem]

theorem lower_rank (θ : Twist) : (lower L H θ).rank = L*H := by
  suffices h' : ((lower L H θ).rank : ℂ) = (L:ℂ)*H by exact_mod_cast h'
  rw [rank_of_proj (lower_proj θ), lower, fold, Matrix.trace_mul_cycle,
    unitary', one_mul, blocks_trace]
  simp [fibre, P_trace, Cell]

theorem hopping_lb (θ : Twist) :
    (hopping L H θ - (5:ℂ) • (1-lower L H θ)).PosSemidef := by
  have h' := blocks_pos (fun k : Cell L H => fibre θ h k - (5:ℂ) • (1 - fibre θ P k))
    (fun _ => h_lower _ _)
  rw [blocks_sub, blocks_smul, blocks_sub, blocks_one] at h'
  have hb := h'.mul_mul_conjTranspose_same (U L H θ)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    mul_one, Matrix.sub_mul, unitary] at hb
  exact hb

theorem hopping_hermitian (θ : Twist) : (hopping L H θ).IsHermitian := by
  have hd := (hopping_lb (L := L) (H := H) θ).isHermitian.eq
  rw [conjTranspose_sub, conjTranspose_smul, star_ofNat, (lower_proj θ).compl.symm] at hd
  exact sub_left_injective hd

theorem parent_hermitian (θ : Twist) (μ : ℝ) (N₀ : ℕ) :
    LinearMap.adjoint (parent L H θ μ N₀) = parent L H θ μ N₀ :=
  physical_adj (hopping_hermitian θ) _ _

/-- Comparison for the actual (O1)–(O2) model. Neither side has a hypothesis
on the many-body spectrum, the filling, the size or the value of the twists. -/
theorem parent_bound (θ : Twist) (ψ : State (Orb (Cell L H))) :
    samples (lower L H θ) ψ + 5 * energy (dΓ (1-lower L H θ)) ψ ≤
      7 * energy (bare (hopping L H θ)) ψ :=
  bare_lb (lower_proj θ) (hopping_lb θ) ψ

end FCI.Box
