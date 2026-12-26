module

public import FCI.MeshLink

/-!
# Projectively flat transport in a common Hilbert space
-/

@[expose] public section
noncomputable section
open Module Matrix
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box.Mesh

variable {k : ℕ} [NeZero k] {ε : ℝ}

def right (p : Cell k k) : Cell k k := (p.1+1,p.2)
def up (p : Cell k k) : Cell k k := (p.1,p.2+1)

theorem next_x (p : Cell k k) : p+(1,0) = right p := Prod.ext rfl (add_zero _)
theorem next_y (p : Cell k k) : p+(0,1) = up p := Prod.ext (add_zero _) rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

structure Flat (V : Cell k k → Submodule ℂ E) where
  X : ∀ p, (V p) →ₗ[ℂ] (V (right p))
  Y : ∀ p, (V p) →ₗ[ℂ] (V (up p))
  ω : ℂ
  norm : ‖ω‖ = 1
  flux : ω ^ (k*k) = cubeRoot
  face : ∀ p, (X (up p)).comp (Y p) = ω • (Y (right p)).comp (X p)

theorem Flat.spread {V : Cell k k → Submodule ℂ E} (g : Flat V)
    {C : ∀ p, Module.End ℂ (V p)}
    (hc : ∀ p, (C p).IsSymmetric) (hr : ∀ p, finrank ℂ (V p) = 3)
    (he : 0 < ε) (hx : ∀ p, Link (C p) (C (right p)) (g.X p) ε)
    (hy : ∀ p, Link (C p) (C (up p)) (g.Y p) ε) :
    (hc 0).eigenvalues (hr 0) 0 - (hc 0).eigenvalues (hr 0) 2 ≤ 20000*k*ε := by
  let b (p) := ((hc p).eigenvectorBasis (hr p)).toBasis
  let T p := LinearMap.toMatrix (b p) (b (right p)) (g.X p)
  let U p := LinearMap.toMatrix (b p) (b (up p)) (g.Y p)
  let H : Grid k ε :=
    { val := fun p => (hc p).eigenvalues (hr p)
      X := T
      Y := U
      ω := g.ω
      norm := g.norm
      flux := g.flux
      order := fun p => (hc p).eigenvalues_antitone _
      east := fun p => by rw [next_x]; exact (hx p).edge _ _ _ _
      north := fun p => by rw [next_y]; exact (hy p).edge _ _ _ _
      faces := fun p => by
        rw [next_y,next_x]
        unfold T U
        rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,g.face]
        exact map_smul (LinearMap.toMatrix (b p) (b (up (right p)))) g.ω
          ((g.Y (right p)).comp (g.X p)) }
  exact H.width he

end FCI.Box.Mesh
