module

public import FCI.EdgeMatch

/-!
# Sorted spectra on a mesh with non-orthogonal edge maps
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box.Mesh

abbrev Levels := Fin 3 → ℝ

structure Edge (x y : Levels) (T : M₃) (ε : ℝ) : Prop where
  norm : ∀ i j, ‖T i j‖ ≤ 2
  inverse : ∃ S : M₃, S*T = 1 ∧ ∀ i j, ‖S i j‖ ≤ 2
  error : ∀ i j, |y i-x j| * ‖T i j‖ ≤ ε

variable {x y : Levels} {T : M₃} {ε : ℝ}

theorem sorted (hx : Antitone x) (hy : Antitone y) (σ : Equiv.Perm (Fin 3))
    (h : ∀ i, x i - y (σ i) ≤ ε) (i : Fin 3) : x i - y i ≤ ε := by
  by_contra! hn
  have hs : (Iic i).image σ ⊆ Iio i := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    apply mem_Iio.mpr
    by_contra! he
    linarith only [hx (mem_Iic.mp hk),hy he,h k,hn]
  have := card_le_card hs
  rw [card_image_of_injective _ σ.injective,Fin.card_Iic,Fin.card_Iio] at this
  omega

theorem Edge.spectrum (h : Edge x y T ε) (hx : Antitone x) (hy : Antitone y) (i : Fin 3) :
    |y i-x i| ≤ 2048*ε := by
  obtain ⟨S,he,hs⟩ := h.inverse
  obtain ⟨σ,hσ⟩ := match_edge h.norm hs he
  have ha (j) : |y (σ j)-x j| ≤ 2048*ε := by
    linarith only [h.error (σ j) j,
      mul_le_mul_of_nonneg_left (hσ j) (abs_nonneg (y (σ j)-x j))]
  rw [abs_le]
  constructor
  · linarith only [sorted hx hy σ (ε := 2048*ε) (fun j => by
      linarith only [(abs_le.mp (ha j)).1]) i]
  exact sorted hy hx σ.symm (fun j => by simpa using (abs_le.mp (ha (σ.symm j))).2) i

end FCI.Box.Mesh
