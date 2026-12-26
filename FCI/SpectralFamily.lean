module

public import FCI.SpectralStep

/-!
# Smooth periodic projectors from smooth moving energy origins
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


structure Isolated (N : ℕ) (η δ : ℝ) (K : Operators L H) : Prop where
  gap : 0 < δ
  thin : η ≤ δ/128
  large : 3 < finrank ℂ (Space L H)
  smooth : Smooth (fun t => matrixOf (K t))
  first : ∀ t, K (turnX t) = K t
  second : ∀ t, K (turnY t) = K t
  island : ∀ t, Island N η δ (K t)

structure BandFamily (N : ℕ) (η δ : ℝ) (K : Operators L H) (T : Family L H) : Prop where
  path : Isolated N η δ K
  smooth : Smooth T
  physical : ∀ t, Physical N η δ (K t) (T t)

theorem BandFamily.first (h : BandFamily N η δ K T) (t : Twist) : T (turnX t) = T t := by
  have h' := (h.physical (turnX t)).toLowest
  rw [h.path.first] at h'
  exact h'.unique (h.physical t).toLowest

theorem BandFamily.second (h : BandFamily N η δ K T) (t : Twist) : T (turnY t) = T t := by
  have h' := (h.physical (turnY t)).toLowest
  rw [h.path.second] at h'
  exact h'.unique (h.physical t).toLowest

theorem Isolated.of_center (h : Isolated N η δ K) {f : Twist → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : ∀ t c, Slice N η δ (K t) c → |c - f t| ≤ δ/16) :
    ∃ T, BandFamily N η δ K T := by
  let A := fun t => offset (K t) (f t)
  have ha := offset_smooth h.smooth hf
  choose c hs using fun t => slice (h.island t) h.large
  have hw := fun t => (hs t).window h.gap h.thin (hc _ _ (hs t))
  refine ⟨circleBand A (δ/2),h,?_,fun t => (hs t).physical h.gap h.thin (hc _ _ (hs t))⟩
  exact smooth_contour (half_pos h.gap).le ha fun t => (hw t).choose_spec.separated

theorem BandFamily.step (h : BandFamily N η δ K T) (g : Isolated N η δ J)
    (hw : ∀ t, Small (J t-K t) (δ/64)) :
    ∃ U, BandFamily N η δ J U ∧ ∀ t,
      Set.InjOn (U t).toEuclideanLin (LinearMap.range (T t).toEuclideanLin) := by
  have hh := smooth_mean h.path.smooth h.smooth (fun t => (h.physical t).positive)
  obtain ⟨U,hu⟩ := g.of_center hh
    (fun t _ hc => (h.physical t).next hc g.gap g.thin (hw t))
  exact ⟨U,hu,fun t => (h.physical t).injective (hu.physical t) g.gap g.thin (hw t)⟩

end SpectralBand
end FCI.Box
